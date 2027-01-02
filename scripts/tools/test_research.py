"""Use actual Elan, Lean, Beam, Cargo and SQLite with a small throwaway project."""
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parent
COMMAND = [sys.executable, TOOLS.parent / "research.py"]


class Workflow(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "Local 研究"
        shutil.copytree(TOOLS / "megaloogle/examples", self.root, ignore=shutil.ignore_patterns(".lake"))
        self.env = dict(os.environ, MEGALURBO_TIMING="1", LEAN_PATH="/wrong",
                        MEGALOOGLE_DIR="/wrong", LEAN_GEOMETRY_LEAN="/wrong",
                        LEAN_SYSROOT="/wrong", MEGALURBO_HOME="/wrong")

    def run_cli(self, *args, ok=True):
        proc = sp.run([*COMMAND, *args], cwd=self.root, env=self.env, text=True,
                      capture_output=True, timeout=120)
        self.assertEqual(proc.returncode == 0, ok, (args, proc.stdout, proc.stderr))
        return proc

    def test_workflow(self):
        self.assertEqual(self.run_cli("status").stdout.strip(), "off")
        self.run_cli("setup", "--prepared")
        self.run_cli("build", "+Check")
        self.run_cli("index", "--scope", "branch")
        self.run_cli("doctor")
        self.run_cli("check", "test/Check.lean")
        query = ("search", "show", "Doubles.twice_eq", "--full", "--at", "Check")
        fresh = self.run_cli(*query)
        self.assertIn("exact Doubles.twice_eq n", fresh.stdout)
        self.assertNotIn("interface=owner", fresh.stderr)
        draft = self.root / ".research/drafts/Proof.lean"
        source = "import Doubles\nexample (n : Nat) : Doubles.twice n = 2 * n := by\n  exact Doubles.twice_eq n\n"
        draft.write_text(source)
        self.run_cli("setup", "--prepared", "+Check")
        self.assertEqual(draft.read_text(), source)
        self.run_cli("errors", draft.name, ok=False)
        with sp.Popen([*COMMAND, "serve"], cwd=self.root, env=self.env,
                      text=True, stdout=sp.PIPE) as server:
            try:
                self.assertEqual(server.stdout.readline().strip(), "ready")
                for args in [("serve",), ("setup", "--prepared"), ("index",), ("build", "+Check")]:
                    self.run_cli(*args, ok=False)
                self.assertEqual(self.run_cli("status").stdout.strip(), "ready")
                live = self.run_cli(*query)
                self.assertEqual(fresh.stdout, live.stdout)
                self.assertIn("interface=owner", live.stderr)
                errors = json.loads(self.run_cli("errors", draft.name).stdout)
                self.assertEqual(errors["status"], "clean")
                goal = json.loads(self.run_cli("goal", "Proof.lean:3:3").stdout)
                self.assertEqual(goal["before"][0]["target"], "Doubles.twice n = 2 * n")
                self.assertEqual(goal["after"], [])
                self.run_cli("verify", draft.name)
                self.assertEqual(json.loads(self.run_cli("identity", draft.name).stdout)["strict_exit"], 0)
                draft.write_text(source.replace("exact Doubles.twice_eq n", "exact n"))
                changed = json.loads(self.run_cli("errors", draft.name).stdout)
                self.assertGreater(changed["counts"]["error"], 0)
                self.assertIsNone(changed["strict_exit"])
                (self.root / "Doubles/Basic.lean").touch()
                self.assertEqual(self.run_cli("errors", draft.name, ok=False).returncode, 75)
            finally:
                self.run_cli("stop")
                self.assertEqual(server.wait(timeout=30), 0)
        self.assertEqual(self.run_cli("status").stdout.strip(), "off")
        self.assertEqual(self.run_cli("search", "build", ok=False).returncode, 1)


if __name__ == "__main__":
    unittest.main()
