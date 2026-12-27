"""Exercise the issuer and root CI command paths with recording tools, without Lean."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

if __package__:
    from . import acceptance, check_independent
else:
    import acceptance
    import check_independent


class IndependentTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.clients = self.root / "test/independent"
        shutil.copytree(acceptance.ROOT / "test/independent", self.clients)
        (self.root / "scripts").mkdir()
        for name in ("acceptance.py", "ci_project.sh", "check_independent.py"):
            shutil.copy(acceptance.ROOT / "scripts" / name, self.root / "scripts")
        for name in ("check_imports", "check_dependency_lock", "check_knowledge_map", "check_samples"):
            (self.root / f"scripts/{name}.py").touch()
        (self.root / "scripts/check_external.py").write_text("""
import sys
with open("calls", "a") as log:
    print("check_external", *sys.argv[1:], file=log)
""")
        (self.root / "lakefile.toml").write_text('testDriver = "Fixture"\n')
        (self.root / "docs").mkdir()
        (self.root / "docs/upstreams.json").write_text(json.dumps({"project": {"lean_revision": "a"*40}}))
        tables = self.root / "docs/kawa-audits"
        tables.mkdir()
        for table in ("axioms.tsv", "edges.tsv"):
            (tables / table).write_text(table)
        (self.root / "scripts/check_kawa.py").write_text("""
import os
import subprocess
from pathlib import Path
if os.getenv("FAIL_KAWA"):
    raise SystemExit("KAWA client failed")
for name in ("KahlerLecture", "KahlerIntegration"):
    subprocess.run(["lean", "-DwarningAsError=true", "test/independent/" + name + ".lean"], check=True)
out = Path(".lake/kawa-audit")
out.mkdir(parents=True, exist_ok=True)
for table in ("axioms.tsv", "edges.tsv"):
    (out / table).write_text(table)
""")
        for name, script in {
            "git": "exit 0",
            "lake": 'if [ "$1" = env ]; then shift; exec "$@"; fi',
            "lean": r"""
echo "$@" >> calls
if [ "$1" = --githash ]; then echo "$HASH"; exit; fi
case "$*" in
  *"$FAIL_CLIENT") exit 1 ;;
  *GaussianAxioms.lean)
    if [ "$OMIT_OUTPUT" = 1 ]; then exit 0; fi
    awk '/^#print axioms / {print "\047" $3 "\047 depends on axioms: [propext]"}' "$2" ;;
esac
""",
        }.items():
            executable = self.root / name
            executable.write_text("#!/bin/sh\n" + script + "\n")
            executable.chmod(0o755)

    def replay(self, ci, *, ok=True, **overrides):
        calls = self.root / "calls"
        calls.write_text("")
        env = dict(os.environ)
        env.update(PATH=str(self.root) + os.pathsep + env["PATH"], HASH="a"*40, FAIL_CLIENT="none", FAIL_KAWA="")
        env.pop("PAPER_RETIREMENT", None)
        env.update(overrides)
        commands = [("bash", "scripts/ci_project.sh", ".")] if ci else acceptance.CHECKS
        for command in commands:
            result = subprocess.run(command, cwd=self.root, env=env, capture_output=True, text=True)
            if result.returncode:
                break
        self.assertEqual(result.returncode == 0, ok, (result.args, result.stdout, result.stderr))
        return calls.read_text().splitlines(), result.stdout + result.stderr

    def test_independent_clients_and_base_audit_handoff(self):
        for ci, signal in [(False, "false"), (True, None), (True, "true"), (True, "false")]:
            with self.subTest(ci=ci, signal=signal):
                calls, _ = self.replay(ci, **({"PAPER_RETIREMENT": signal} if signal else {}))
                self.assertIn("--githash", calls)
                # The post-retirement CI worker runs the deployed auditor directly.
                deployed = ci and signal == "false"
                if ci:
                    self.assertEqual([c for c in calls if c.startswith("check_external")],
                                     [] if deployed else ["check_external --build"])
                actual = [line for line in calls if "test/independent/" in line]
                expected = ["-DwarningAsError=true " + ("--run " if f.name == "LibraryAxioms.lean" else "")
                            + str(f.relative_to(self.root)) for f in self.clients.rglob("*.lean")
                            if not (deployed and f.name in {"KahlerAuxiliary.lean", "LibraryAxioms.lean"})]
                self.assertCountEqual(actual, expected)

    def test_only_routine_ci_omits_the_historical_comparison(self):
        self.replay(True, PAPER_RETIREMENT="false", FAIL_KAWA="1")
        for signal in ("true", "", "unknown"):
            with self.subTest(signal=signal):
                self.replay(True, ok=False, PAPER_RETIREMENT=signal, FAIL_KAWA="1")
        for name in ("KahlerLecture.lean", "KahlerIntegration.lean", "DLSMain.lean", "DLSIntrinsic.lean"):
            with self.subTest(client=name):
                self.replay(True, ok=False, PAPER_RETIREMENT="false", FAIL_CLIENT=name)
        self.replay(True, ok=False, PAPER_RETIREMENT="true", FAIL_CLIENT="KahlerAuxiliary.lean")
        self.replay(True, ok=False, PAPER_RETIREMENT="true", FAIL_CLIENT="LibraryAxioms.lean")

    def test_ci_checks_lecture_clients_and_both_tables(self):
        _, log = self.replay(True, ok=False, FAIL_KAWA="1")
        self.assertIn("KAWA client failed", log)
        for table in ("axioms.tsv", "edges.tsv"):
            with self.subTest(table=table):
                path = self.root / "docs/kawa-audits" / table
                path.write_text("unexpected")
                _, log = self.replay(True, ok=False)
                self.assertIn(f"docs/kawa-audits/{table}", log)
                path.write_text(table)

    def test_wrong_compiler_and_failing_client(self):
        for ci in (False, True):
            with self.subTest(ci=ci, failure="compiler"):
                _, log = self.replay(ci, ok=False, HASH="b"*40)
                self.assertIn("Lean revision", log)
            with self.subTest(ci=ci, failure="client"):
                _, log = self.replay(ci, ok=False, FAIL_CLIENT="GaussianDensityPublic.lean")
                self.assertIn("GaussianDensityPublic.lean", log)

    def test_incomplete_axiom_output(self):
        _, log = self.replay(False, ok=False, OMIT_OUTPUT="1")
        self.assertIn("Missing or mismatched axiom evidence", log)

    def test_gaussian_targets_survive_joint_client_and_output_changes(self):
        for filename in ("GaussianAxioms.lean", "InitialGaussianAxioms.lean"):
            client = self.clients / filename
            names = [line.split()[2] for line in client.read_text().splitlines()
                     if line.startswith("#print axioms ")]
            keep = check_independent.PROJECTION if filename == "GaussianAxioms.lean" else names[0]

            def check(targets):
                client.write_text("".join(f"#print axioms {name}\n" for name in targets))
                output = "".join(f"'{name}' depends on axioms: [propext,\n Quot.sound]\n" for name in targets)
                check_independent.check_gaussian(client, output)

            check([*names, "LeanGeometry.extra"])
            for targets in ([keep], [*names[:-1], "LeanGeometry.extra"], [*names, keep]):
                with self.subTest(filename=filename, size=len(targets)), self.assertRaises(ValueError):
                    check(targets)

    def test_inventory_and_named_projection_check(self):
        extra = self.clients / "Unregistered.lean"
        extra.touch()
        _, log = self.replay(False, ok=False)
        self.assertIn(extra.name, log)
        extra.unlink()
        client = self.clients / "GaussianAxioms.lean"
        target = "continuousAt_chart_normalProjection"
        client.write_text(client.read_text().replace(target, "continuousAt_normalHessian"))
        _, log = self.replay(False, ok=False)
        self.assertIn(target, log)


if __name__ == "__main__":
    unittest.main()
