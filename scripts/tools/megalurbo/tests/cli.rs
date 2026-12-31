//! End-to-end tests against the pinned local Lean distribution. No network or packages.
use std::env;
use std::fs;
use std::os::unix::fs::{DirBuilderExt, symlink};
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

const CLI: &str = env!("CARGO_BIN_EXE_megalurbo");
const STRICT: &[&str] = &["-j2", "-DautoImplicit=false", "-DwarningAsError=true"];

struct Project(PathBuf);

impl Project {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = env::temp_dir().join(format!(
            "megalurbo-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        let root = Self(path.canonicalize().unwrap());
        root.write("lean-toolchain", "leanprover/lean4:v4.36.0\n");
        root
    }

    fn write(&self, file: &str, text: &str) {
        fs::write(self.0.join(file), text).unwrap();
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(CLI);
        cmd.current_dir(&self.0)
            .env("MEGALURBO_HOME", self.0.join("state"))
            .env("MEGALURBO_AGENT", "test")
            .env_remove("MEGALURBO_TIMING")
            .env("LEAN_PATH", &self.0)
            .args(args);
        cmd
    }

    fn run(&self, args: &[&str], code: i32) -> Output {
        let out = self.command(args).output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{args:?} {out:?}");
        out
    }

    fn official(&self, program: &str, args: &[&str]) -> Output {
        let elan = env::var_os("ELAN_HOME")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(env::var_os("HOME").unwrap()).join(".elan"));
        Command::new(
            elan.join("toolchains/leanprover--lean4---v4.36.0/bin")
                .join(program),
        )
        .current_dir(&self.0)
        .env("LEAN_PATH", &self.0)
        .env_remove("LEAN_SYSROOT")
        .args(args)
        .output()
        .unwrap()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn captured_input_matches_official_file_diagnostics() {
    let project = Project::new();
    let name = "Probeα.lean";
    for (source, code) in [
        ("theorem τ (α : Nat) : α = α := rfl\n#print axioms τ\n", 0),
        ("def wrong : Nat := \"αβ\"\n", 1),
        ("def unused (α : Nat) : Nat := 1\n", 1),
        ("theorem bogus : False := by sorry\n", 1),
        ("theorem recovered : True := True.intro\n", 0),
    ] {
        project.write(name, source);
        let direct = project.official("lean", &[STRICT, &[name]].concat());
        assert_eq!(direct.status.code(), Some(code), "{direct:?}");
        let check = project.run(&["check", name], code);
        assert_eq!(check.stdout, direct.stdout);
        assert_eq!(check.stderr, direct.stderr);
    }
}

#[test]
fn changed_imports_and_same_name_projects_are_independent() {
    let a = Project::new();
    let b = Project::new();
    for p in [&a, &b] {
        p.write("Use.lean", "import Dep\nexample : answer = 1 := rfl\n");
    }
    let compile = |p: &Project, n: usize| {
        p.write("Dep.lean", &format!("def answer : Nat := {n}\n"));
        let out = p.official("lean", &["-o", "Dep.olean", "Dep.lean"]);
        assert!(out.status.success(), "{out:?}");
    };
    compile(&a, 1);
    compile(&b, 2);
    let check = ["check", "Use.lean"];
    a.run(&check, 0);
    // Both clients share admission state but use distinct import roots.
    let other = b
        .command(&check)
        .env("MEGALURBO_HOME", a.0.join("state"))
        .output()
        .unwrap();
    assert_eq!(other.status.code(), Some(1), "{other:?}");
    compile(&a, 2);
    a.run(&check, 1);
    compile(&a, 1);
    a.run(&check, 0);
}

#[test]
fn rejects_explicit_bypass_external_sources_and_unpinned_tools() {
    let p = Project::new();
    let outside = Project::new();
    outside.write("Outside.lean", "example : True := trivial\n");
    symlink(outside.0.join("Outside.lean"), p.0.join("Link.lean")).unwrap();
    p.run(&["check", "Link.lean"], 64);
    p.write("Probe.lean", "set_option debug.skipKernelTC true\n");
    p.run(&["check", "Probe.lean"], 64);
    p.run(&["audit", "Probe.lean"], 64);
    p.write("Probe.lean", "example : True := trivial\n");
    p.write("lean-toolchain", "leanprover/lean4:stable\n");
    p.run(&["check", "Probe.lean"], 64);
}

#[test]
fn audit_preserves_arguments_and_exit_but_discards_stale_success() {
    let p = Project::new();
    p.write(
        "Audit.lean",
        r#"def main (args : List String) : IO UInt32 := do
  IO.println (String.intercalate "|" args)
  return 23
"#,
    );
    let out = p.run(&["audit", "Audit.lean", "α β", "--external"], 23);
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "α β|--external\n");
    // A successful child can still leave an invalid result for the caller.
    p.write(
        "Audit.lean",
        r#"def main : IO Unit := IO.FS.writeFile "Audit.lean" "-- changed""#,
    );
    p.run(&["audit", "Audit.lean"], 75);
}

#[test]
fn strict_lake_build_fails_on_warnings_and_recovers() {
    let p = Project::new();
    p.write(
        "lakefile.toml",
        "name = \"strictBuild\"\n[[lean_lib]]\nname = \"Lib\"\n",
    );
    let init = p.official("lake", &["--no-cache", "update"]);
    assert!(init.status.success(), "{init:?}");
    p.run(&["build", "--help"], 64);
    p.run(&["build", "+"], 64);
    p.run(&["build", "+--help"], 64);
    p.write("Lib.lean", "theorem pending : True := by sorry\n");
    p.run(&["build", "Lib"], 1);
    assert!(p.0.join(".lake/megalurbo.incomplete").is_file());
    p.write("Other.lean", "example : True := trivial\n");
    p.run(&["check", "Other.lean"], 70);
    p.run(&["build", "Other"], 64);
    p.write("Lib.lean", "theorem proven : True := trivial\n");
    let reader = fs::File::open(&p.0).unwrap();
    reader.lock_shared().unwrap();
    p.run(&["build", "Lib"], 70);
    drop(reader);
    p.run(&["build", "Lib"], 0);
    assert!(!p.0.join(".lake/megalurbo.incomplete").exists());
    p.run(&["check", "Other.lean"], 0);
    fs::create_dir(p.0.join(".research")).unwrap();
    p.write(
        ".research/Draft.lean",
        "set_option debug.skipKernelTC true\n",
    );
    p.run(&["build", "+Lib"], 0);
    p.write("Lib.lean", "set_option debug.skipKernelTC true\n");
    p.run(&["build", "Lib"], 64);
    assert!(p.0.join(".lake/build/lib/lean/Lib.olean").is_file());
}

#[test]
fn abandoned_running_lease_blocks_until_explicit_recovery() {
    let p = Project::new();
    p.run(&["slots", "1"], 0);
    p.write("Check.lean", "example : True := trivial\n");
    // Mimic the unlocked on-disk record left after the owner dies.
    p.write("state/job.10.run.check.lost", "");
    p.run(&["check", "Check.lean"], 70);
    p.run(&["recover"], 0);
    p.run(&["check", "Check.lean"], 0);
}

#[test]
fn queued_revision_is_discarded_after_an_edit() {
    let p = Project::new();
    p.run(&["slots", "1"], 0);
    p.write("Check.lean", "theorem before : True := trivial\n");
    p.write(
        "Block.lean",
        r#"def main : IO UInt32 := do
  IO.FS.writeFile "ready" ""
  for _ in [:1200] do
    if ← System.FilePath.pathExists "release" then return 0
    IO.sleep 25
  return 1
"#,
    );
    let mut owner = p.command(&["audit", "Block.lean"]).spawn().unwrap();
    let until = Instant::now() + Duration::from_secs(20);
    let wait_for = |file: &str| {
        while !p.0.join(file).exists() {
            assert!(Instant::now() < until, "missing {file}");
            std::thread::sleep(Duration::from_millis(10));
        }
    };
    wait_for("ready");
    let client = p
        .command(&["check", "Check.lean"])
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    wait_for("state/job.2.wait.check.test");
    p.run(&["recover"], 70);
    p.run(&["slots", "2"], 70);
    p.write("Check.lean", "theorem after : True := trivial\n");
    p.write("release", "");
    assert!(owner.wait().unwrap().success());
    let out = client.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(75), "{out:?}");
    p.run(&["check", "Check.lean"], 0);
}

#[test]
#[ignore = "requires bundled lean-beam-mcp and Python 3"]
fn watch_invalidates_an_already_open_dependent() {
    use std::io::{BufRead, BufReader, Write};

    let p = Project::new();
    p.write(
        "lakefile.toml",
        "name = \"previewTest\"\n[[lean_lib]]\nname = \"P\"\n",
    );
    fs::create_dir(p.0.join("P")).unwrap();
    let a = "P/A.lean";
    let b = "P/B.lean";
    p.write(a, "def answer : Nat := 42\n");
    p.write(b, "import P.A\nexample : answer = 42 := rfl\n");
    let init = p.official("lake", &["--no-cache", "update"]);
    assert!(init.status.success(), "{init:?}");

    let mut child = p
        .command(&["watch", "2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    let mut check = |name: &str, status: &str| {
        writeln!(child.stdin.as_mut().unwrap(), "{name}").unwrap();
        let reply = lines.next().expect("unexpected end of watch").unwrap();
        assert!(
            reply.contains(&format!(r#""status":"{status}""#)),
            "{reply}"
        );
    };
    check(b, "clean");
    // A is itself previewed after the edit. Advancing a global stamp here
    // would make the stale B appear valid, even with update and sync.
    p.write(a, "def answer : Nat := 43\n");
    check(a, "clean");
    check(b, "errors");
    p.write(a, "def answer : Nat := 42\n");
    check(b, "clean");
    assert!(child.wait().unwrap().success());
}

fn scratch(p: &Project, limit: &str) -> Command {
    p.run(&["scratch", "drafts"], 0);
    let mut cmd = p.command(&["pool", limit]);
    cmd.current_dir(p.0.join("drafts")).env_remove("LEAN_PATH");
    cmd
}

#[test]
fn scratch_rejects_mutable_configuration_aliases_and_local_import_roots() {
    for name in [
        "lakefile.lean",
        ".lake",
        "Alias.lean",
        "lakefile.toml",
        "local-path",
    ] {
        let p = Project::new();
        let mut cmd = scratch(&p, "2");
        p.write("drafts/A.lean", "example : True := trivial\n");
        let dir = p.0.join("drafts");
        match name {
            ".lake" => fs::create_dir(dir.join(name)).unwrap(),
            "Alias.lean" => symlink("A.lean", dir.join(name)).unwrap(),
            "local-path" => {
                cmd.env("LEAN_PATH", &dir);
            }
            _ => p.write(&format!("drafts/{name}"), ""),
        }
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(64), "{name} {out:?}");
    }
}

#[test]
fn scratch_rejects_duplicate_and_unsafe_submissions_before_launch() {
    use std::io::Write;
    for request in ["A.lean\t./A.lean", "Skip.lean"] {
        let p = Project::new();
        let mut cmd = scratch(&p, "2");
        p.write("drafts/A.lean", "example : True := trivial\n");
        p.write("drafts/Skip.lean", "set_option debug.skipKernelTC true\n");
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "{request}").unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(64), "{out:?}");
        assert!(out.stdout.is_empty());
    }
}

#[test]
#[ignore = "starts real Beam workers in private scratch roots"]
fn scratch_keeps_versions_independent_across_waves_and_evictions() {
    use std::io::{BufRead, BufReader, Write};
    for capacity in ["1", "2"] {
        let p = Project::new();
        p.run(&["slots", capacity], 0);
        let mut owner = scratch(&p, "2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = owner.stdin.take().unwrap();
        let mut output = BufReader::new(owner.stdout.take().unwrap()).lines();
        let mut expect = |items: &[(&str, usize, &str)]| {
            let replies: Vec<_> = items
                .iter()
                .map(|_| output.next().expect("missing reply").unwrap())
                .collect();
            for (name, version, status) in items {
                assert!(
                    replies.iter().any(|s| s
                        .contains(&format!(r#""path":"{name}","version":{version},"#))
                        && s.contains(&format!(r#""status":"{status}""#))),
                    "{replies:?}"
                );
            }
        };
        p.write("drafts/A.lean", "def peer : Nat := 42\n");
        p.write("drafts/B.lean", "example : True := 42\n");
        writeln!(input, "A.lean\tB.lean").unwrap();
        expect(&[("A.lean", 1, "clean"), ("B.lean", 1, "errors")]);
        p.write("drafts/A.lean", "def peer : Nat := True\n");
        p.write("drafts/B.lean", "example : True := trivial\n");
        writeln!(input, "B.lean\tA.lean").unwrap();
        expect(&[("B.lean", 2, "clean"), ("A.lean", 2, "errors")]);
        p.write("drafts/A.lean", "def peer : Nat := 42\n");
        writeln!(input, "A.lean").unwrap();
        expect(&[("A.lean", 3, "clean")]);
        p.write("drafts/C.lean", "example : True := by sorry\n");
        writeln!(input, "C.lean").unwrap();
        expect(&[("C.lean", 1, "warnings")]);
        writeln!(input, "B.lean").unwrap();
        expect(&[("B.lean", 1, "clean")]);
        writeln!(input, "!reset\nA.lean").unwrap();
        expect(&[("A.lean", 1, "clean")]);
        p.write("drafts/lakefile.toml", "name = \"other\"\n");
        writeln!(input, "A.lean").unwrap();
        drop(input);
        assert_eq!(owner.wait().unwrap().code(), Some(64));
        assert!(output.next().is_none());
    }
}

#[test]
#[ignore = "starts a real Beam worker for an unresolved import"]
fn a_peer_source_is_not_an_import_artifact() {
    use std::io::Write;
    let p = Project::new();
    let mut cmd = scratch(&p, "2");
    p.write("drafts/A.lean", "def peer : Nat := 42\n");
    p.write("drafts/B.lean", "import A\nexample : peer = 42 := rfl\n");
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "A.lean\nB.lean").unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(70), "{out:?}");
    let replies = String::from_utf8(out.stdout).unwrap();
    assert_eq!(replies.lines().count(), 1);
    assert!(replies.contains(r#""path":"A.lean""#));
    assert!(!p.0.join("drafts/A.olean").exists());
}
