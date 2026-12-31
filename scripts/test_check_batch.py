"""Scope, attempt isolation and evidence tests. No live worktree or compiler needed."""
from contextlib import chdir, redirect_stdout
import fcntl
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import check_batch as batch
else:
    import check_batch as batch

LIB = "LeanGeometry"
A, B, C = "LeanGeometry.Seed", "LeanGeometry.Caller", "LeanGeometry.Other"
TEST = "LeanGeometryTests"
T, U = TEST + ".Direct", TEST + ".Other"
EXAMPLE = "test/independent/Example.lean"
GRAPH = {LIB: set(), A: set(), B: {A}, C: set(), TEST: {T, U}, T: {B}, U: {C}, EXAMPLE: {B}}


def write(path, text="fixture"):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


class BatchTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.enterContext(chdir(temp.name))
        self.output = self.enterContext(redirect_stdout(io.StringIO()))
        for path in (*batch.PINS, batch.AUDIT, EXAMPLE, "examples/starter/GeometryStarter.lean"):
            write(path)
        for mod in GRAPH:
            if mod == EXAMPLE:
                continue
            base = Path(*mod.split("."))
            path = base.with_suffix(".lean")
            write(path if mod.startswith(LIB + ".") or mod == LIB else Path("test") / path)
            for suffix in (".olean", ".ilean"):
                write(batch.BUILD / base.with_suffix(suffix))
        write(batch.REGISTRY, "module\n\nimport " + T + "\n")
        self.enterContext(patch.object(batch.ci, "imports", side_effect=lambda files, **options:
                             {k: set(GRAPH[k]) for k in files}))
        self.enterContext(patch.object(batch.check_independent, "check_compiler"))
        self.enterContext(patch.object(batch, "revision", return_value="abc123"))
        self.args = SimpleNamespace(action="check", modules=[A], clients=[T], build_only=False,
                                    jobs=1, use=[T + ":1"])

    def plan(self, changes):
        return batch.impact(batch.ci.sources(Path(LIB)), batch.ci.sources(Path("test") / TEST),
                            {EXAMPLE: Path(EXAMPLE)}, GRAPH, changes)

    def test_scope(self):
        p = self.plan({"LeanGeometry/Seed.lean", "test/LeanGeometryTests.lean", "scripts/Tool.lean"})
        self.assertEqual(p["modules"], [B, A])
        self.assertEqual(p["clients"], [T])
        self.assertEqual(p["independent"], [EXAMPLE])
        self.assertEqual(p["other_lean"], ["scripts/Tool.lean"])
        self.assertFalse(p["outside"])
        self.assertEqual(self.plan({"test/LeanGeometryTests/Direct.lean"})["audit"], [B, A])
        self.assertEqual(self.plan({"LeanGeometry/Removed.lean"})["outside"], ["LeanGeometry/Removed.lean"])
        self.assertTrue(self.plan({"lean-toolchain"})["outside"])

    def test_registration_is_opt_in_and_idempotent(self):
        before = batch.REGISTRY.read_bytes()
        with patch.object(batch.ci, "imports", return_value={TEST: {T}}):
            batch.register([U], False)
            self.assertEqual(before, batch.REGISTRY.read_bytes())
            batch.register([U, U], True)
        batch.register([U], True)
        self.assertEqual(batch.REGISTRY.read_text().count("import " + U), 1)
        with self.assertRaises(ValueError):
            batch.register(["Missing"], True)

    def test_batch_cannot_write_over_a_live_session(self):
        with batch.research.workspace(write=False):
            with self.assertRaisesRegex(ValueError, "Workspace busy"):
                batch.check(self.args, "T1", None)
        write(".lake/megalurbo.incomplete")
        with self.assertRaisesRegex(ValueError, "interrupted"):
            batch.check(self.args, "T1", None)

    def test_named_scope(self):
        self.assertEqual(batch.targeted(self.args)["sites"], [["test/LeanGeometryTests/Direct.lean", 1]])
        self.args.use = [U + ":1"]
        with self.assertRaises(ValueError):
            batch.targeted(self.args)
        self.args.clients = [U]
        with self.assertRaisesRegex(ValueError, "do not import"):
            batch.targeted(self.args)

    @staticmethod
    def run_tool(cmd, **kwargs):
        if "--external" in cmd:
            mods = cmd[cmd.index("--external")+1:]
            for mod in mods:
                print(f"Module {mod} (1 declarations)\n  {mod}.test", file=kwargs["stdout"])
            print(f"Checked {len(mods)} declarations (0 private) in {len(mods)} modules. Axioms [propext]",
                  file=kwargs["stdout"])
        return subprocess.CompletedProcess(cmd, 0)

    def test_checks_evidence_staleness_and_failure(self):
        with patch.object(batch.subprocess, "run", side_effect=self.run_tool) as runner:
            self.assertEqual(batch.check(self.args, "T3+T7", None), 0)
            self.assertEqual(batch.status("T7+T3"), 0)
            self.assertEqual(batch.status("T37"), 1)
            self.assertEqual(runner.call_count, 2)
            self.assertIn("mathematical acceptance not assessed", self.output.getvalue())
            self.assertIn("clients=1 independent=0 audit=1", self.output.getvalue())
            self.assertNotIn("client pointer", self.output.getvalue())
            with patch("sys.argv", ["check_batch", "status", "--details", "T7+T3"]):
                self.assertEqual(batch.main(), 0)
            self.assertIn("client pointer test/LeanGeometryTests/Direct.lean:1", self.output.getvalue())
            with patch("sys.argv", ["check_batch", "status", "T7+T3", "--covers", A, T]):
                self.assertEqual(batch.main(), 0)
            self.assertIn("checked targets " + A + " " + T, self.output.getvalue())
            for absent in (B, T[:-1], U):
                self.assertEqual(batch.status("T3+T7", covers=[A, absent]), 1)
            self.assertEqual(runner.call_count, 2)
        folder = batch.STORE / "T3+T7"
        for source in ("LeanGeometry/Caller.lean", "lean-toolchain", ".lake/build/lib/lean/LeanGeometry/Seed.olean",
                       folder / "attempt-1/audit.log"):
            old = Path(source).read_bytes()
            write(source, "different")
            self.assertEqual(batch.status("T3+T7"), 1)
            Path(source).write_bytes(old)
        self.assertEqual(batch.status("T3+T7"), 0)
        with patch.object(batch.subprocess, "run", return_value=subprocess.CompletedProcess([], 0)):
            with self.assertRaisesRegex(ValueError, "Incomplete external audit"):
                batch.check(self.args, "T3+T7", None)
        self.assertEqual(batch.status("T3+T7"), 1)
        self.assertEqual(json.loads((folder / "attempt-1/result.json").read_text())["state"], "checked")
        self.assertEqual(json.loads((folder / "attempt-2/result.json").read_text())["state"], "incomplete")

    def test_joint_and_local_are_distinct(self):
        plan = self.plan({"LeanGeometry/Seed.lean"})
        plan["audit"].append(C)
        self.args.action = "verify"
        with patch.object(batch, "scope", return_value=plan), \
             patch.object(batch.subprocess, "run", side_effect=self.run_tool) as runner:
            self.assertEqual(batch.check(self.args, "joint", "base"), 0)
            self.assertEqual(runner.call_count, 3)
            self.assertIn(EXAMPLE, runner.call_args_list[1].args[0])
            self.assertIn("joint axiom audit", self.output.getvalue())
            self.assertEqual(batch.status("joint", covers=[A, B, T, EXAMPLE]), 0)
            self.assertEqual(batch.status("joint", covers=[C]), 1)  # audit only
        added = write("LeanGeometry/Another.lean")
        self.assertEqual(batch.status("joint"), 1)
        self.assertEqual(batch.status("joint", covers=[A, T]), 1)
        added.unlink()
        self.args.action = "check"
        self.args.build_only = True
        with patch.object(batch.subprocess, "run", side_effect=self.run_tool) as runner:
            self.assertEqual(batch.check(self.args, "T1", None), 0)
            self.assertEqual(runner.call_count, 1)
        row = json.loads((batch.STORE / "T1/attempt-1/result.json").read_text())
        self.assertEqual(row["passed"], ["strict build"])
        self.assertEqual(batch.status("T1", covers=[A, T]), 1)

    def test_first_coded_diagnostic_keeps_full_log(self):
        def fail(cmd, **kw):
            print("M.lean:3:2: warning(lean.unusedVariables): extra binder\n" + "x" * 900,
                  file=kw["stdout"])
            return subprocess.CompletedProcess(cmd, 0)
        with patch.object(batch.subprocess, "run", side_effect=fail):
            with self.assertRaisesRegex(ValueError, "extra binder"):
                batch.check(self.args, "Diag", None)
        self.assertEqual(batch.status("Diag", details=True), 1)
        self.assertNotIn("x" * 100, self.output.getvalue())
        self.assertIn("x" * 900, (batch.STORE / "Diag/attempt-1/build.log").read_text())

    def test_failure_and_lock(self):
        with patch.object(batch.subprocess, "run", return_value=subprocess.CompletedProcess([], 1)):
            with self.assertRaisesRegex(ValueError, "exit 1"):
                batch.check(self.args, "T10", None)
        with (batch.STORE / "T10/.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                batch.check(self.args, "T10", None)
        self.assertEqual(batch.status("T10"), 1)
        for bad in ("../bad", "T3+T3", "T3+"):
            with self.assertRaises(ValueError):
                batch.key(bad)

    def test_mid_build_change(self):
        def mutate(cmd, **kw):
            write("LeanGeometry/Seed.lean", "changing")
            return self.run_tool(cmd, **kw)
        with patch.object(batch.subprocess, "run", side_effect=mutate):
            with self.assertRaisesRegex(ValueError, "inputs or outputs changed"):
                batch.check(self.args, "T12", None)
        self.assertEqual(batch.status("T12"), 1)

    def test_missing_artifact_does_not_hide_other_results(self):
        with patch.object(batch.subprocess, "run", side_effect=self.run_tool), \
                patch.object(batch, "source_digest", wraps=batch.source_digest) as digest:
            self.assertEqual(batch.check(self.args, "T4", None), 0)
            self.assertEqual(digest.call_count, 2)
            self.args.clients, self.args.use, self.args.build_only = [], [], True
            self.assertEqual(batch.check(self.args, "T5", None), 0)
        (batch.BUILD / "LeanGeometryTests/Direct.ilean").unlink()
        self.output.truncate(0)
        self.output.seek(0)
        with patch("sys.argv", ["check_batch", "status", "T4", "T5"]):
            self.assertEqual(batch.main(), 1)
        self.assertIn("no current pass", self.output.getvalue())
        self.assertIn("build-only", self.output.getvalue())

    def test_status_reports_diagnostic_or_interruption(self):
        def fail(cmd, **kwargs):
            print("progress\n  error: bad binder\n" + "x" * 900, file=kwargs["stdout"])
            return subprocess.CompletedProcess(cmd, 1)
        with patch.object(batch.subprocess, "run", side_effect=fail):
            with self.assertRaisesRegex(ValueError, "bad binder"):
                batch.check(self.args, "T1", None)
        self.assertEqual(batch.status("T1"), 1)
        self.assertIn("bad binder", self.output.getvalue())
        self.assertNotIn("x" * 100, self.output.getvalue())
        with self.assertRaises(KeyboardInterrupt):
            with batch.attempt("T1", "check") as (run, row):
                self.assertEqual(batch.status("T1"), 1)
                self.assertIn("running", self.output.getvalue())
                raise KeyboardInterrupt()
        row["state"] = "running"
        batch.save(run / "result.json", row)
        self.assertEqual(batch.status("T1"), 1)
        self.assertIn("interrupted", self.output.getvalue())

    def test_named_target_rejects_missing_local_import(self):
        with patch.object(batch.ci, "imports", return_value=GRAPH | {A: {LIB + ".Missing"}}):
            with self.assertRaisesRegex(ValueError, "missing local imports"):
                batch.targeted(self.args)

    def test_only_mutating_named_inputs_invalidates_discovery(self):
        def change(files, **kwargs):
            write(changing, "edited during discovery")
            return GRAPH
        with patch.object(batch.ci, "imports", side_effect=change):
            changing = "LeanGeometry/Other.lean"
            self.assertEqual(batch.targeted(self.args)["modules"], [A])
            changing = "LeanGeometry/Caller.lean"
            with self.assertRaisesRegex(ValueError, "changed during import discovery"):
                batch.targeted(self.args)

    def test_status_rejects_misfiled_receipt(self):
        with patch.object(batch.subprocess, "run", side_effect=self.run_tool):
            self.assertEqual(batch.check(self.args, "T3+T7", None), 0)
        record = batch.STORE / "T3+T7" / "attempt-1/result.json"
        row = json.loads(record.read_bytes())
        for change in (dict(item="T37"), dict(attempt=2)):
            batch.save(record, row | change)
            self.assertEqual(batch.status("T3+T7"), 1)

    def test_indirect_registration_is_checked_on_reuse(self):
        graph = GRAPH | {TEST: {U}, U: {T}}
        with patch.object(batch.ci, "imports", return_value=graph), \
                patch.object(batch.subprocess, "run", side_effect=self.run_tool):
            self.assertEqual(batch.check(self.args, "T8", None), 0)
        write("test/LeanGeometryTests/Other.lean", "module\n")
        self.assertEqual(batch.status("T8"), 1)


if __name__ == "__main__":
    unittest.main()
