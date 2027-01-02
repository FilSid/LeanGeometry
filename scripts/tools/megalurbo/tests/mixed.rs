//! Small offline probes against pinned, unmodified Lake and Lean.
use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::process::{Child, Command, Output, Stdio};
use std::thread::sleep;
use std::time::{Duration, Instant};

struct Trial(PathBuf);

impl Trial {
    fn new(name: &str, slots: &str) -> Self {
        let path = std::env::temp_dir().join(format!("megalurbo-{}-{name}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        let trial = Self(path.canonicalize().unwrap());
        for project in ["build", "client"] {
            fs::create_dir(trial.0.join(project)).unwrap();
            trial.write(
                &format!("{project}/lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            );
        }
        trial.write(
            "build/lakefile.toml",
            "name = \"scratch\"\n[[lean_lib]]\nname = \"Demo\"\n",
        );
        trial.write("build/lake-manifest.json", r#"{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"scratch","lakeDir":".lake","fixedToolchain":false}"#);
        fs::create_dir(trial.0.join("build/Demo")).unwrap();
        trial.write("client/Check.lean", "example : True := trivial\n");
        finish(trial.start("build", &["slots", slots]), 0);
        trial
    }

    fn write(&self, name: &str, source: &str) {
        fs::write(self.0.join(name), source).unwrap();
    }

    fn start(&self, project: &str, args: &[&str]) -> Child {
        Command::new(env!("CARGO_BIN_EXE_megalurbo"))
            .current_dir(self.0.join(project))
            .env("MEGALURBO_HOME", self.0.join("state"))
            .env("MEGALURBO_AGENT", project)
            .env("MEGALURBO_TIMING", "1")
            .env_remove("LEAN_PATH")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .args(args)
            .spawn()
            .unwrap()
    }

    fn build(&self) -> Child {
        self.start("build", &["build", "--mixed", "Demo"])
    }
}

impl Drop for Trial {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn finish(mut child: Child, code: i32) -> Output {
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(20) {
            let _ = child.kill();
            panic!("stalled process {:?}", child.wait_with_output());
        }
        sleep(Duration::from_millis(10));
    }
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    out
}

#[test]
fn one_seat_delegates_all_modules_and_rejects_bad_output() {
    let t = Trial::new("serial", "1");
    t.write("build/Demo/Left.lean", "def a : Nat := 2\n");
    t.write("build/Demo/Right.lean", "def b : Nat := 3\n");
    let source = "import Demo.Left\nimport Demo.Right\nexample : a + b = 5 := rfl\n";
    t.write("build/Demo.lean", source);
    for expected in [3, 0] {
        let out = finish(t.build(), 0);
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("lake_leaves={expected}\n")),
            "{out:?}"
        );
    }
    // Ordinary Lake and a new official compiler must be able to use the
    // artifacts after the temporary compiler directory is gone.
    let olean = t.0.join("build/.lake/build/lib/lean/Demo.olean");
    let stamp = fs::metadata(&olean).unwrap().modified().unwrap();
    finish(t.start("build", &["build", "Demo"]), 0);
    assert_eq!(stamp, fs::metadata(&olean).unwrap().modified().unwrap());
    t.write(
        "client/Consumer.lean",
        "import Demo\nexample : a + b = 5 := rfl\n",
    );
    let client = Command::new(env!("CARGO_BIN_EXE_megalurbo"))
        .current_dir(t.0.join("client"))
        .env("MEGALURBO_HOME", t.0.join("state"))
        .env("LEAN_PATH", olean.parent().unwrap())
        .args(["check", "Consumer.lean"])
        .spawn()
        .unwrap();
    finish(client, 0);
    let marker = t.0.join("build/.lake/megalurbo.incomplete");
    t.write("build/Demo.lean", "example : False := by sorry\n");
    finish(t.build(), 1);
    assert!(marker.exists());
    finish(t.start("build", &["check", "Demo.lean"]), 70);
    t.write("build/Demo.lean", source);
    finish(t.build(), 0);
    assert!(!marker.exists());
    assert!(
        !fs::read_dir(t.0.join("state"))
            .unwrap()
            .any(|p| p.unwrap().path().is_dir())
    );
}

#[test]
fn independent_check_can_finish_during_a_module_but_same_view_is_locked() {
    let t = Trial::new("overlap", "2");
    // Both ready modules would hold a seat until release. With the reservation
    // in effect only one can run and the separate check can still complete.
    let block = r#"
#eval show IO Unit from do
  IO.FS.writeFile "ready" ""
  for _ in [:1500] do
    if ← System.FilePath.pathExists "release" then return
    IO.sleep 20
  throw (IO.userError "no release")
"#;
    t.write("build/Demo/Left.lean", block);
    t.write("build/Demo/Right.lean", block);
    t.write("build/Demo.lean", "import Demo.Left\nimport Demo.Right\n");
    let mut build = t.build();
    let start = Instant::now();
    while !t.0.join("build/ready").exists() {
        assert!(start.elapsed() < Duration::from_secs(10));
        assert!(
            build.try_wait().unwrap().is_none(),
            "{:?}",
            build.wait_with_output()
        );
        sleep(Duration::from_millis(10));
    }
    let facade = t.0.join(format!("state/lake-{}", build.id()));
    assert!(matches!(
        fs::File::open(&facade).unwrap().try_lock(),
        Err(fs::TryLockError::WouldBlock)
    ));
    finish(t.start("client", &["check", "Check.lean"]), 0);
    finish(t.start("build", &["check", "Demo.lean"]), 70);
    assert!(build.try_wait().unwrap().is_none());
    t.write("build/release", "");
    finish(build, 0);
    assert!(!facade.exists());
}
