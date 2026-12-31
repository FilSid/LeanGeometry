//! The pinned Lake driver and its private per-build compiler delegate.
use crate::gate::{Kind, Lease, state};
use std::fs::File;
use std::io::{Error, Write};
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::{Command, ExitStatus};
use std::{env, fs, io};

// Lake 4.36 has no jobserver. Its documented installation override lets us
// admit individual module compilations without changing Lake's build graph.
// This bounds Lean module jobs only, not arbitrary project scripts or C tools.
pub fn build(bin: &Path, lake: &mut Command) -> io::Result<ExitStatus> {
    let home = state()?;
    let root = home.join(format!("lake-{}", std::process::id()));
    fs::create_dir(&root)?;
    let delegates = File::open(&root)?;
    let result = (|| {
        let sysroot = bin
            .parent()
            .ok_or_else(|| Error::other("missing Lean root"))?;
        for dir in ["include", "lib", "share", "src"] {
            symlink(sysroot.join(dir), root.join(dir))?;
        }
        let tools = root.join("bin");
        fs::create_dir(&tools)?;
        for item in fs::read_dir(bin)? {
            let entry = item?;
            if entry.file_name() != "lean" {
                symlink(entry.path(), tools.join(entry.file_name()))?;
            }
        }
        symlink(env::current_exe()?, tools.join("lean"))?;
        if let Some(agent) = env::var_os("MEGALURBO_AGENT") {
            lake.env("MEGALURBO_AGENT", agent);
        }
        let status = lake
            .env("MEGALURBO_HOME", &home)
            .env("MEGALURBO_LEAF_ROOT", &root)
            .env("LAKE_OVERRIDE_LEAN", "1")
            .env("LEAN_SYSROOT", &root)
            .status();
        // Lake may exit before its children on interruption. Drain all issued
        // delegates before removing the facade or releasing the view/driver.
        delegates.lock()?;
        let status = status?;
        // Even a no-op build must have probed this facade. Lake itself
        // silently accepts an unsuccessful --githash probe.
        let count = fs::metadata(root.join("seen"))
            .map_err(|_| Error::other("Lake did not confirm the delegated Lean toolchain"))?
            .len();
        if env::var_os("MEGALURBO_TIMING").is_some() {
            eprintln!("megalurbo lake_leaves={count}");
        }
        Ok(status)
    })();
    fs::remove_dir_all(&root)?;
    result
}

pub fn worker(bin: &Path, root: &Path) -> io::Result<u8> {
    let lifetime = File::open(root)?;
    lifetime
        .try_lock_shared()
        .map_err(|_| Error::other("Lake driver closing"))?;
    let path = root.join("bin/lean");
    let compiler = bin.join("lean").canonicalize()?;
    let delegate = env::current_exe()?.canonicalize()?;
    if root.parent() != Some(state()?.as_path())
        || env::args_os().next().as_deref() != Some(path.as_os_str())
        || path.canonicalize()? != delegate
        || compiler == delegate
        || !Path::new(crate::INCOMPLETE).is_file()
    {
        return Err(Error::other("invalid Lake compiler delegation"));
    }
    let args: Vec<_> = env::args().skip(1).collect();
    let probe = args == ["--githash"];
    let seen = root.join("seen");
    let _seat = if probe {
        None
    } else {
        let [flags @ .., setup, file, json] = args.as_slice() else {
            return Err(Error::other("expected Lake module arguments"));
        };
        if setup != "--setup"
            || json != "--json"
            || flags.iter().any(|s| {
                s.starts_with("-t")
                    || s.starts_with("--trust")
                    || s.starts_with("--run")
                    || s.starts_with("--setup")
                    || s.contains("debug.skipKernelTC")
            })
        {
            return Err(Error::other("unsupported Lake compiler arguments"));
        }
        let mut sources = flags
            .iter()
            .filter(|s| !s.starts_with('-') && s.ends_with(".lean"));
        let source = sources
            .next()
            .filter(|_| sources.next().is_none())
            .ok_or_else(|| Error::other("expected a single Lake source"))?;
        let seat = Lease::enter(Kind::Leaf)?;
        // Lake can supply per-module options in its generated setup JSON.
        // Some of its dependency sources also lie outside the parent snapshot.
        crate::check_source(&fs::read_to_string(file)?)?;
        crate::check_source(&fs::read_to_string(source)?)?;
        Some(seat)
    };
    let status = Command::new(compiler)
        .args(args)
        .env_remove("MEGALURBO_LEAF_ROOT")
        .env_remove("MEGALURBO_HOME")
        .env_remove("MEGALURBO_AGENT")
        .env_remove("LAKE_OVERRIDE_LEAN")
        .env_remove("LEAN_SYSROOT")
        .status()?;
    if status.success() {
        if probe {
            File::create_new(seen)?;
        } else {
            File::options().append(true).open(seen)?.write_all(b".")?;
        }
    }
    Ok(status.code().unwrap_or(70) as u8)
}
