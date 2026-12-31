//! Preview only in an isolated root with immutable external dependencies.
//! Beam can refresh the edited leaf while retaining stale imported modules.
//! Compare against the state at owner creation, never the last synchronization.
use crate::beam::Beam;
use crate::gate::{Kind, Lease};
use crate::{Stamp, current, document, snapshot, tools, view};
use std::env;
use std::io::{self, BufRead, Write};
use std::path::Path;

fn same_environment(initial: &[Stamp], now: &[Stamp], leaf: &Path) -> bool {
    let is_dependency = |s: &&Stamp| leaf == Path::new("./lakefile.lean") || s.0 != leaf;
    initial
        .iter()
        .filter(is_dependency)
        .eq(now.iter().filter(is_dependency))
}

pub fn watch(bin: &Path, limit: usize) -> io::Result<u8> {
    let _exclusive = view(true)?;
    crate::readable()?;
    let root = env::current_dir()?;
    let mut owner: Option<(Vec<Stamp>, Beam)> = None;
    for request in io::stdin().lock().lines() {
        let line = request?;
        if line == "!reset" {
            if let Some((_, mut session)) = owner.take() {
                session.close()?;
            }
            continue;
        }
        let (path, source) = document(&line)?;
        let lease = Lease::enter(Kind::Check)?;
        // Own the session inside this lease. Any failure joins the owner first.
        let mut active = owner.take();
        if bin != tools()? || !current(&path, &source) {
            return Ok(75);
        }
        if (Path::new("lakefile.lean").exists() || Path::new("lakefile.toml").exists())
            && !Path::new("lake-manifest.json").is_file()
        {
            return Err(io::Error::other(
                "prepare dependencies with Lake before watch",
            ));
        }
        let before = snapshot()?;
        let leaf = Path::new(".").join(&path);
        if !before.iter().any(|s| s.0 == leaf) {
            return Err(io::Error::other("preview requires a project source"));
        }
        if active
            .as_ref()
            .is_some_and(|(initial, _)| !same_environment(initial, &before, &leaf))
            && let Some((_, mut session)) = active.take()
        {
            session.close()?;
        }
        let (initial, mut session) = match active {
            Some(session) => session,
            None => (
                before.clone(),
                Beam::start(&root, &bin.join("lean-beam-mcp"), limit)?,
            ),
        };
        let reply = session.sync(&path, &source)?;
        if before != snapshot()? || !current(&path, &source) || bin != tools()? {
            return Ok(75);
        }
        drop(lease);
        let mut out = io::stdout().lock();
        writeln!(out, "{reply}")?;
        out.flush()?;
        owner = Some((initial, session));
    }
    if let Some((_, mut session)) = owner {
        session.close()?;
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn upstream_edit_invalidates_next_dependent_even_if_already_previewed() {
        let a = Path::new("./P/A.lean");
        let b = Path::new("./P/B.lean");
        let initial = vec![(a.into(), 1, 0, 0, 8), (b.into(), 2, 0, 0, 8)];
        let mut changed = initial.clone();
        changed[0].3 += 1;
        assert!(same_environment(&initial, &changed, a));
        assert!(!same_environment(&initial, &changed, b));
        changed[1].3 += 1;
        assert!(!same_environment(&initial, &changed, b));
        assert!(!same_environment(&initial, &changed, a));
        assert!(!same_environment(&initial, &initial[1..], b));
        assert!(!same_environment(&initial[1..], &initial, b));
    }

    #[test]
    fn config_is_never_an_editable_leaf() {
        let lake = Path::new("./lakefile.lean");
        let initial = vec![(lake.into(), 1, 0, 0, 4)];
        let mut changed = initial.clone();
        changed[0].1 += 1;
        assert!(!same_environment(&initial, &changed, lake));
    }
}
