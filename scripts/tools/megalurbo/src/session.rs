//! One explicit foreground owner per worktree. A small FIFO carries unique
//! request IDs only. File contents and results stay in the private state dir.
use crate::{current, document, gate, invalid, readable, tool_env, tools, view};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::unix::{fs::MetadataExt, process::CommandExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use std::{env, thread};

fn directory() -> io::Result<PathBuf> {
    let m = fs::metadata(".")?;
    Ok(gate::state()?.join(format!("owner-{}-{}", m.dev(), m.ino())))
}

pub fn serve(bin: &Path) -> io::Result<u8> {
    readable()?;
    let mut cmd = Command::new("python3");
    tool_env(&mut cmd, bin)?;
    // No import search in the project or the user's Python installation.
    let loader = r#"import sys, types
for name, code in zip(('beam','position','version','interface','context'),sys.argv[1:6],strict=True):
    module = types.ModuleType(name)
    sys.modules[name] = module
    exec(compile(code,name+'.py','exec'),module.__dict__)
sys.modules['context'].main(*sys.argv[6:])"#;
    Err(cmd
        .args([
            "-I",
            "-u",
            "-c",
            loader,
            include_str!("beam.py"),
            include_str!("position.py"),
            include_str!("version.py"),
            include_str!("interface.py"),
            include_str!("context.py"),
        ])
        .arg(bin)
        .arg(directory()?)
        .arg(include_str!("Imports.lean"))
        .exec())
}

fn transact(bin: &Path, action: &str, arg: &str, input: &[u8]) -> io::Result<(u8, Vec<u8>)> {
    let dir = directory()?;
    let not_running =
        || io::Error::other("no live owner here, start 'megalurbo serve' in this project");
    let owner = File::open(dir.join("lock")).map_err(|_| not_running())?;
    let _turn = gate::mutex(&dir.join("turn"))?;
    if gate::try_take(&owner)? {
        return Err(not_running());
    }
    let _lease = (action != "stop")
        .then(|| gate::Lease::enter(gate::Kind::Check))
        .transpose()?;
    let _view = (action != "stop")
        .then(|| view(action != "stdin"))
        .transpose()?;
    if action != "stop" {
        readable()?;
    }
    let token = format!(
        "{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(io::Error::other)?
            .as_nanos()
    );
    let request = dir.join(&token);
    let response = dir.join(format!("{token}.out"));
    let result = (|| {
        let mut msg = File::create_new(&request)?;
        for field in [
            env::current_dir()?.into_os_string(),
            bin.as_os_str().into(),
            env::var_os("LEAN_PATH").unwrap_or_default(),
            env::var_os("LEAN_SRC_PATH").unwrap_or_default(),
            action.into(),
            arg.into(),
            env::var_os("LG_MODULE").unwrap_or_default(),
            env::var_os("LG_NAME").unwrap_or_default(),
            env::var_os("LG_CLIENT").unwrap_or_default(),
        ] {
            msg.write_all(field.as_encoded_bytes())?;
            msg.write_all(&[0])?;
        }
        msg.write_all(input)?;
        drop(msg);
        let mut pipe = File::options()
            .read(true)
            .write(true)
            .open(dir.join("in"))?;
        let id = pipe.metadata()?.ino();
        writeln!(pipe, "{token}")?;
        let mut delay = 1;
        loop {
            if response.try_exists()? {
                break;
            }
            if gate::try_take(&owner)? || !fs::metadata(dir.join("in")).is_ok_and(|m| m.ino() == id)
            {
                if response.try_exists()? {
                    break;
                }
                return Err(not_running());
            }
            thread::sleep(Duration::from_millis(delay));
            delay = (delay + 1).min(8);
        }
        let mut f = File::open(&response)?;
        let mut code = [0];
        f.read_exact(&mut code)?;
        let mut bytes = Vec::new();
        f.read_to_end(&mut bytes)?;
        Ok((code[0], bytes))
    })();
    let _ = fs::remove_file(request);
    let _ = fs::remove_file(response);
    result
}

pub fn inspect(bin: &Path, action: &str, arg: &str) -> io::Result<u8> {
    let name = if matches!(action, "goal" | "hover") {
        let mut parts = arg.rsplitn(3, ':');
        for _ in 0..2 {
            if !parts
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .is_some_and(|i| i > 0)
            {
                return Err(invalid("expected FILE.lean:LINE:COLUMN (one-based)"));
            }
        }
        parts
            .next()
            .ok_or_else(|| invalid("expected FILE.lean:LINE:COLUMN"))?
    } else {
        arg
    };
    let (path, source) = document(name)?;
    if path.to_str() != Some(name) {
        return Err(invalid("use the canonical project-relative filename"));
    }
    let (code, bytes) = transact(bin, action, arg, source.as_bytes())?;
    if tools()? != bin || !current(&path, &source) {
        return Ok(75);
    }
    if action == "verify" && code == 1 {
        io::stdout().write_all(&bytes)?;
        return Ok(1);
    }
    output(code, &bytes)
}

pub fn lookup(bin: &Path, module: &str, name: &str) -> io::Result<u8> {
    let (code, bytes) = transact(bin, "type", module, name.as_bytes())?;
    output(code, &bytes)
}

pub fn stop() -> io::Result<u8> {
    let (code, bytes) = transact(Path::new(""), "stop", "", b"")?;
    output(code, &bytes)
}

fn output(code: u8, bytes: &[u8]) -> io::Result<u8> {
    if code == 0 {
        io::stdout().write_all(bytes)?;
    } else {
        io::stderr().write_all(bytes)?;
    }
    Ok(code)
}

pub fn lean(bin: &Path, args: &[String]) -> io::Result<u8> {
    let fresh = || {
        let lease = gate::Lease::enter(gate::Kind::Check)?;
        let view = view(false)?;
        readable()?;
        Ok::<_, io::Error>((lease, view))
    };
    let mut official = Command::new(bin.join("lean"));
    official.args(args);
    if args != ["--stdin"]
        || env::var_os("LG_MODULE").is_none()
        || !directory().is_ok_and(|d| d.join("in").exists())
    {
        let _guard = fresh()?;
        return Ok(official.status()?.code().unwrap_or(70) as u8);
    }
    let mut script = Vec::new();
    io::stdin().read_to_end(&mut script)?;
    let source = env::var("LG_CLIENT_FILE").unwrap_or_default();
    match transact(bin, "stdin", &source, &script)? {
        (0, bytes) => {
            if env::var_os("MEGALURBO_TIMING").is_some() {
                eprintln!("megalurbo interface=owner");
            }
            output(0, &bytes)
        }
        (64, _) => {
            // Unknown programs, unsupported environments and negative queries
            // must keep the official status, diagnostics and current environment.
            let _guard = fresh()?;
            let mut child = official.stdin(Stdio::piped()).spawn()?;
            let sent = child.stdin.take().unwrap().write_all(&script);
            let status = child.wait()?;
            if status.success() {
                sent?
            }
            Ok(status.code().unwrap_or(70) as u8)
        }
        (code, bytes) => output(code, &bytes),
    }
}
