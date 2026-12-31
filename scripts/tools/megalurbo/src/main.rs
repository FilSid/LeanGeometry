mod beam;
mod gate;
mod mixed;
mod pool;
mod preview;
mod session;
use gate::{Kind, Lease};
use preview::watch;
use std::fs::File;
use std::io::{Error, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::{env, fs, io};

const HELP: &str = "Megalurbo • official Lean 4.36.0 on macOS or Linux
From a trusted project with a fixed dependency view:
  megalurbo check FILE.lean            strict fresh Lean on captured bytes
  megalurbo serve                     foreground environment owner for this root
  megalurbo goal FILE:LINE:COLUMN     goals before and after the tactic
  megalurbo hover FILE:LINE:COLUMN    native Lean hover at a one-based position
  megalurbo type MODULE NAME          full declaration interface
  megalurbo preview FILE.lean         incremental diagnostics
  megalurbo errors FILE.lean          first error and diagnostic changes
  megalurbo verify FILE.lean          record a fresh strict check for this revision
  megalurbo identity FILE.lean        live identities and last strict status
  megalurbo stop                      retire the local owner
  megalurbo audit FILE.lean [ARGS...]  strict fresh Lean --run in an isolated view
  megalurbo build TARGET...            exclusive strict Lake build
  megalurbo build --mixed TARGET...    admit Lake compiler jobs individually
  megalurbo scratch DIR               create isolated loose-file project
  megalurbo pool DOCS                 share a scratch owner, tab-separated batches
  megalurbo watch [DOCS]               one saved path per line, JSON previews
  megalurbo slots N                    set shared admission limit (default 3)
  megalurbo recover                    clear abandoned leases ONLY after inspection
Use a precomputed LEAN_PATH for project imports. See docs/research-setup.md.";

fn invalid(s: &str) -> Error {
    Error::new(io::ErrorKind::InvalidInput, s.to_owned())
}

fn tools() -> io::Result<PathBuf> {
    let pin = fs::read_to_string("lean-toolchain")?;
    if pin.trim() != "leanprover/lean4:v4.36.0" {
        return Err(invalid("expected leanprover/lean4:v4.36.0 in project root"));
    }
    let root = env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .ok_or_else(|| invalid("missing Elan home"))?;
    root.join("toolchains/leanprover--lean4---v4.36.0/bin")
        .canonicalize()
}

fn command(bin: &Path, name: &str) -> io::Result<Command> {
    let mut cmd = Command::new(bin.join(name));
    tool_env(&mut cmd, bin)?;
    Ok(cmd)
}

fn tool_env(cmd: &mut Command, bin: &Path) -> io::Result<()> {
    let path = env::var_os("PATH").unwrap_or_default();
    cmd.env_clear();
    for key in [
        "HOME",
        "TMPDIR",
        "LANG",
        "LC_ALL",
        "ELAN_HOME",
        "LEAN_PATH",
        "LEAN_SRC_PATH",
    ] {
        if let Some(v) = env::var_os(key) {
            cmd.env(key, v);
        }
    }
    cmd.env(
        "PATH",
        env::join_paths([bin.to_owned()].into_iter().chain(env::split_paths(&path)))
            .map_err(Error::other)?,
    )
    .stdin(Stdio::null());
    Ok(())
}

fn document(name: &str) -> io::Result<(PathBuf, String)> {
    let root = env::current_dir()?;
    let full = Path::new(name).canonicalize()?;
    let p = full
        .strip_prefix(root)
        .map_err(|_| invalid("file must be inside this project"))?;
    if !full.is_file()
        || !p.to_string_lossy().ends_with(".lean")
        || p.as_os_str().as_encoded_bytes().starts_with(b"-")
    {
        return Err(invalid("expected a .lean source path"));
    }
    let source = fs::read_to_string(&full)?;
    check_source(&source)?;
    Ok((p.to_owned(), source))
}

fn check_source(source: &str) -> io::Result<()> {
    if source.contains("debug.skipKernelTC") {
        return Err(invalid("explicit kernel bypass option is unsupported"));
    }
    Ok(())
}

// A cooperating writer never joins an active reader. Beam may prepare imports
// even before synchronization, so its owner needs an isolated writable view.
fn view(write: bool) -> io::Result<File> {
    for name in [".lake", ".lake/build"] {
        if Path::new(name).is_symlink() {
            return Err(invalid("use a private project with its own .lake/build"));
        }
    }
    let f = File::open(".")?;
    if write {
        if !gate::try_take(&f)? {
            return Err(Error::other(
                "workspace busy, use a private build or preview root",
            ));
        }
    } else {
        f.try_lock_shared()
            .map_err(|e| Error::other(format!("workspace unavailable: {e}")))?;
    }
    Ok(f)
}

const INCOMPLETE: &str = ".lake/megalurbo.incomplete";
fn readable() -> io::Result<()> {
    if Path::new(INCOMPLETE).try_exists()? {
        return Err(Error::other(
            "unfinished build, repair the same target list in this view or use a clean one",
        ));
    }
    Ok(())
}

fn current(path: &Path, source: &str) -> bool {
    fs::read(path).is_ok_and(|b| b == source.as_bytes())
}

fn fresh(bin: &Path, name: &str, audit: Option<&[String]>) -> io::Result<u8> {
    let (path, source) = document(name)?;
    let _lease = Lease::enter(if audit.is_some() {
        Kind::Audit
    } else {
        Kind::Check
    })?;
    let _view = view(false)?;
    readable()?;
    if tools()? != bin || !current(&path, &source) {
        return Ok(75);
    }
    let mut cmd = command(bin, "lean")?;
    cmd.args(["-j2", "-DautoImplicit=false", "-DwarningAsError=true"]);
    let status = if let Some(args) = audit {
        cmd.arg("--run").arg(&path).args(args).status()?
    } else {
        // Lean --stdin FILE keeps the module identity and diagnostic path.
        let mut child = cmd
            .arg("--stdin")
            .arg(&path)
            .stdin(Stdio::piped())
            .spawn()?;
        let sent = child.stdin.take().unwrap().write_all(source.as_bytes());
        let status = child.wait()?;
        if status.success() {
            sent?
        }
        status
    };
    if !current(&path, &source) || tools()? != bin {
        return Ok(75);
    }
    Ok(status.code().unwrap_or(70) as u8)
}

type Stamp = (PathBuf, u64, i64, i64, u64);
fn inputs(dir: &Path, out: &mut Vec<Stamp>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_dir() {
            if !matches!(entry.file_name().to_str(), Some(".git" | ".lake"))
                && path != Path::new("./.research")
            {
                inputs(&path, out)?
            }
        } else if path.extension().is_some_and(|e| e == "lean")
            || matches!(
                entry.file_name().to_str(),
                Some("lean-toolchain" | "lakefile.toml" | "lake-manifest.json")
            )
        {
            if !kind.is_file() {
                return Err(invalid("build sources must be regular files"));
            }
            let m = entry.metadata()?;
            out.push((path, m.ino(), m.ctime(), m.ctime_nsec(), m.len()));
        }
    }
    Ok(())
}

fn snapshot() -> io::Result<Vec<Stamp>> {
    let mut out = vec![];
    inputs(Path::new("."), &mut out)?;
    out.sort_unstable();
    Ok(out)
}

fn build(bin: &Path, targets: &[String]) -> io::Result<u8> {
    let (kind, targets) = match targets {
        [flag, rest @ ..] if flag == "--mixed" => (Kind::Mixed, rest),
        _ => (Kind::Build, targets),
    };
    if targets.is_empty()
        || targets.iter().any(|s| {
            if matches!(s.as_str(), "@" | "@/LeanGeometryTests") {
                return false;
            }
            let s = s.strip_prefix('+').unwrap_or(s);
            s.is_empty()
                || s.starts_with('-')
                || !s
                    .chars()
                    .all(|ch| ch.is_alphanumeric() || "._'".contains(ch))
        })
    {
        return Err(invalid("supply one or more Lean module or library targets"));
    }
    let _lease = Lease::enter(kind)?;
    let _view = view(true)?;
    if !Path::new("lake-manifest.json").is_file() {
        return Err(invalid(
            "prepare and pin the project's Lake dependencies before building",
        ));
    }
    let before = snapshot()?;
    if tools()? != bin {
        return Ok(75);
    }
    for (path, ..) in &before {
        check_source(&fs::read_to_string(path)?)?;
    }
    // A failed or interrupted writer must not let readers trust a mix of
    // old and new outputs. Only a full retry of that target list clears it.
    fs::create_dir_all(".lake")?;
    let marker = Path::new(INCOMPLETE);
    let plan = targets.join("\n");
    if marker.try_exists()? {
        if marker.is_symlink() || fs::read_to_string(marker)? != plan {
            return Err(invalid(
                "different or unknown incomplete build, use a clean project view",
            ));
        }
    } else {
        File::create_new(marker)?.write_all(plan.as_bytes())?;
    }
    let mut cmd = command(bin, "lake")?;
    cmd.env_remove("LEAN_PATH")
        .env("LEAN_NUM_THREADS", "3")
        .args(["--no-cache", "--wfail", "build"])
        .args(targets);
    let status = if kind == Kind::Mixed {
        mixed::build(bin, &mut cmd)?
    } else {
        cmd.status()?
    };
    if !status.success() {
        return Ok(status.code().unwrap_or(70) as u8);
    }
    if before != snapshot()? || tools()? != bin {
        return Ok(75);
    }
    fs::remove_file(marker)?;
    Ok(0)
}

fn number(s: &str) -> io::Result<usize> {
    s.parse()
        .ok()
        .filter(|n| (1..=64).contains(n))
        .ok_or_else(|| invalid("expected a count between 1 and 64"))
}

fn run() -> io::Result<u8> {
    if let Some(root) = env::var_os("MEGALURBO_LEAF_ROOT") {
        return mixed::worker(&tools()?, Path::new(&root));
    }
    let cli: Vec<_> = env::args().skip(1).collect();
    let Some((action, args)) = cli.split_first() else {
        return Err(invalid(HELP));
    };
    match (action.as_str(), args) {
        ("--help" | "help", []) => println!("{HELP}"),
        ("--version", []) => println!("megalurbo {}", env!("CARGO_PKG_VERSION")),
        ("serve", []) => return session::serve(&tools()?),
        ("stop", []) => return session::stop(),
        ("goal" | "hover" | "preview" | "errors" | "verify" | "identity", [arg]) => {
            return session::inspect(&tools()?, action, arg);
        }
        ("type", [module, name]) => return session::lookup(&tools()?, module, name),
        ("slots", [s]) => gate::configure(Some(number(s)?))?,
        ("recover", []) => gate::configure(None)?,
        ("check", [file]) => return fresh(&tools()?, file, None),
        ("audit", [file, rest @ ..]) => return fresh(&tools()?, file, Some(rest)),
        ("build", targets) => return build(&tools()?, targets),
        ("scratch", [dir]) => pool::create(Path::new(dir))?,
        ("pool", [n]) => return pool::serve(&tools()?, number(n)?),
        ("watch", []) => return watch(&tools()?, 4),
        ("watch", [n]) => return watch(&tools()?, number(n)?),
        ("--stdin", []) | ("--json", [_]) | ("-DautoImplicit=false", [_, _])
            if action != "-DautoImplicit=false" || args[0] == "-DwarningAsError=true" =>
        {
            return session::lean(&tools()?, &cli);
        }
        (file, []) if file.ends_with(".lean") && !file.starts_with('-') => {
            return session::lean(&tools()?, &cli);
        }
        _ => return Err(invalid(HELP)),
    }
    Ok(0)
}
fn main() -> ExitCode {
    match run() {
        Ok(75) => {
            eprintln!("megalurbo: inputs changed, discard this result");
            ExitCode::from(75)
        }
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("megalurbo: {e}");
            ExitCode::from(if e.kind() == io::ErrorKind::InvalidInput {
                64
            } else {
                70
            })
        }
    }
}
