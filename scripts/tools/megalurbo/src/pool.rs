//! A single owner for independent drafts in one immutable import environment.
//! No local libraries or build products. Use watch for regular Lean projects.
use crate::{
    Stamp,
    beam::Beam,
    current, document,
    gate::{Kind, Lease},
    invalid, tools, view,
};
use std::collections::HashSet;
use std::io::{BufRead, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::{env, fs, io};

const FILES: [(&str, &str); 3] = [
    ("lean-toolchain", "leanprover/lean4:v4.36.0\n"),
    (
        "lakefile.toml",
        "name = \"scratch\"\nmoreGlobalServerArgs = [\"-Dserver.reportDelayMs=0\"]\n[leanOptions]\nautoImplicit = false\n",
    ),
    (
        "lake-manifest.json",
        r#"{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"scratch","lakeDir":".lake","fixedToolchain":false}"#,
    ),
];

pub fn create(dir: &Path) -> io::Result<()> {
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    for (name, data) in FILES {
        fs::File::create_new(dir.join(name))?.write_all(data.as_bytes())?;
    }
    Ok(())
}

fn layout(group: &[(PathBuf, String)]) -> io::Result<Vec<Stamp>> {
    // Do not allow the other Lake configuration format, even through a
    // case-insensitive alias. Unrelated drafts may be edited during a wave.
    if Path::new("lakefile.lean").try_exists()? {
        return Err(invalid("unexpected Lean Lake configuration"));
    }
    let mut stamps = vec![];
    for item in fs::read_dir(".")? {
        let entry = item?;
        let name = entry.file_name();
        let m = entry.metadata()?;
        let config = FILES.iter().any(|(n, _)| name == *n);
        if !m.is_file()
            || m.nlink() != 1
            || !(config || entry.path().extension().is_some_and(|s| s == "lean"))
        {
            return Err(invalid(
                "pool expects a flat scratch root without local builds, libraries or aliases",
            ));
        }
        if config || group.iter().any(|(p, _)| p.as_os_str() == name) {
            stamps.push((entry.path(), m.ino(), m.ctime(), m.ctime_nsec(), m.len()));
        }
    }
    for (name, data) in FILES {
        if fs::read(name)? != data.as_bytes() {
            return Err(invalid("scratch configuration changed"));
        }
    }
    if stamps.len() != group.len() + FILES.len() {
        return Err(invalid("missing or aliased scratch input"));
    }
    stamps.sort_unstable();
    Ok(stamps)
}

pub fn serve(bin: &Path, limit: usize) -> io::Result<u8> {
    let _exclusive = view(true)?;
    let root = env::current_dir()?;
    layout(&[])?;
    if let Some(paths) = env::var_os("LEAN_PATH") {
        for p in env::split_paths(&paths) {
            if !p.is_absolute()
                || p.starts_with(&root)
                || p.canonicalize().is_ok_and(|q| q.starts_with(&root))
            {
                return Err(invalid("use only frozen external import paths"));
            }
        }
    }
    let mut owner: Option<Beam> = None;
    for request in io::stdin().lock().lines() {
        let line = request?;
        if line == "!reset" {
            if let Some(mut s) = owner.take() {
                s.close()?
            }
            continue;
        }
        let docs = line
            .split('\t')
            .map(document)
            .collect::<io::Result<Vec<_>>>()?;
        let mut ids = HashSet::new();
        for (path, _) in &docs {
            let m = fs::metadata(path)?;
            if path.components().count() != 1 || !ids.insert((m.dev(), m.ino())) {
                return Err(invalid("one distinct saved path per draft required"));
            }
        }
        let mut pending = docs.as_slice();
        while !pending.is_empty() {
            let mut permits = vec![Lease::enter(Kind::Check)?];
            while permits.len() < pending.len().min(limit) {
                let Some(extra) = Lease::try_extra()? else {
                    break;
                };
                permits.push(extra)
            }
            let (group, rest) = pending.split_at(permits.len());
            pending = rest;
            let active = owner.take();
            let before = layout(group)?;
            if tools()? != bin || group.iter().any(|(p, s)| !current(p, s)) {
                return Ok(75);
            }
            let mut session = match active {
                Some(s) => s,
                None => Beam::start(&root, &bin.join("lean-beam-mcp"), limit)?,
            };
            let wave: Vec<_> = group
                .iter()
                .map(|(p, s)| (p.as_path(), s.as_str()))
                .collect();
            session.submit(&wave)?;
            for permit in permits {
                // Return each completed document immediately. Retain the
                // other seats until their diagnostics have arrived.
                let reply = session.reply()?;
                if before != layout(group)?
                    || tools()? != bin
                    || group.iter().any(|(p, s)| !current(p, s))
                {
                    return Ok(75);
                }
                drop(permit);
                let mut out = io::stdout().lock();
                writeln!(out, "{reply}")?;
                out.flush()?;
            }
            owner = Some(session);
        }
    }
    if let Some(mut s) = owner {
        s.close()?
    }
    Ok(0)
}
