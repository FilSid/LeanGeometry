//! One explicitly owned Beam MCP session. Only for saved-file previews in a
//! stable workspace. The caller owns the generation and resource leases.
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdout, Command, Stdio};

pub struct Beam {
    bridge: Child,
    replies: Option<BufReader<ChildStdout>>,
}

impl Beam {
    /// Use the active toolchain's lean-beam-mcp. The embedded stdlib bridge
    /// handles MCP JSON, keeping arbitrary diagnostic text out of the protocol.
    pub fn start(root: &Path, bin: &Path, max_docs: usize) -> io::Result<Self> {
        if max_docs == 0 || !bin.is_absolute() || !bin.is_file() {
            return Err(io::Error::other(
                "expected a Beam executable and a positive document limit",
            ));
        }
        let mut cmd = Command::new("python3");
        crate::tool_env(&mut cmd, bin.parent().unwrap())?;
        let mut bridge = cmd
            .args(["-I", "-u", "-c", include_str!("beam.py")])
            .arg(bin)
            .arg(max_docs.to_string())
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let replies = BufReader::new(bridge.stdout.take().unwrap());
        Ok(Self {
            bridge,
            replies: Some(replies),
        })
    }

    /// Synchronize a single saved document. No save, checkpoint or strict approval.
    /// Drop this owner on failure or a change to the dependency generation.
    pub fn sync(&mut self, relative: &Path, source: &str) -> io::Result<String> {
        self.submit(&[(relative, source)])?;
        self.reply()
    }

    /// The adapter correlates out-of-order MCP responses before emission.
    pub fn submit(&mut self, docs: &[(&Path, &str)]) -> io::Result<()> {
        let input = self.bridge.stdin.as_mut().unwrap();
        writeln!(input, "@{}", docs.len())?;
        for (relative, source) in docs {
            let name = relative
                .to_str()
                .ok_or_else(|| io::Error::other("non-UTF8 path"))?;
            if name.contains(['\n', '\r']) || relative.is_absolute() {
                return Err(io::Error::other("expected a relative, single-line path"));
            }
            writeln!(input, "{} {name}", source.len())?;
            input.write_all(source.as_bytes())?;
        }
        Ok(())
    }

    pub fn reply(&mut self) -> io::Result<String> {
        let mut line = String::new();
        self.replies.as_mut().unwrap().read_line(&mut line)?;
        if !line.ends_with('\n') {
            return Err(io::Error::other("incomplete Beam preview"));
        }
        line.pop();
        Ok(line)
    }

    pub fn close(&mut self) -> io::Result<()> {
        // EOF requests a clean workspace drop. Never report success after
        // an unconfirmed close, including during a generation change.
        // A postcheck can reject a wave with large replies still in flight.
        // Close the reader before joining to avoid waiting on a full pipe.
        self.replies.take();
        if self.bridge.stdin.take().is_some() && !self.bridge.wait()?.success() {
            return Err(io::Error::other("Beam session ended abnormally"));
        }
        Ok(())
    }
}

impl Drop for Beam {
    fn drop(&mut self) {
        if let Err(e) = self.close() {
            eprintln!("{e}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, path::PathBuf};

    #[test]
    #[ignore = "requires the official Lean 4.36.0 toolchain and Python 3"]
    fn real_beam_versions_repairs_eviction_and_stale_input() -> io::Result<()> {
        let base = Path::new(".lab/beam");
        fs::create_dir_all(base)?;
        let root = base.join(format!("test-{}", std::process::id()));
        fs::create_dir(&root)?;
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(root.join("lakefile.toml"), "name = \"megacheck\"\n")?;
        let prefix = Command::new("lean")
            .arg("--print-prefix")
            .current_dir(&root)
            .output()?;
        assert!(prefix.status.success());
        let bin = PathBuf::from(String::from_utf8(prefix.stdout).unwrap().trim())
            .join("bin/lean-beam-mcp");
        let mut owner = Beam::start(&root, &bin, 1)?;
        let good = "example : True := by trivial";
        for (i, (name, body, version, state)) in [
            ("A.lean", good, 1, "clean"),
            ("A.lean", "example : True := by exact 3", 2, "errors"),
            ("A.lean", "example : True := by sorry", 3, "warnings"),
            ("A.lean", good, 4, "clean"),
            ("A.lean", good, 4, "clean"),
            ("B.lean", "#check List.map", 1, "clean"),
            ("A.lean", good, 1, "clean"),
        ]
        .into_iter()
        .enumerate()
        {
            let source = format!("import Std\n-- λ\n{body}\n");
            fs::write(root.join(name), &source)?;
            let response = owner.sync(Path::new(name), &source)?;
            assert!(response.contains(&format!(
                r#""revision":{},"path":"{name}","version":{version},"#,
                i + 1
            )));
            assert!(response.contains(&format!(r#""status":"{state}""#)));
            assert!(response.contains(r#""scope":"preview""#));
        }
        assert!(owner.sync(Path::new("A.lean"), "stale").is_err());
        drop(owner);
        assert!(!root.join("A.olean").exists());
        fs::remove_dir_all(root)
    }
}
