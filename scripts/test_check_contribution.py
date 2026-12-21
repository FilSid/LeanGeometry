"""Exercise the local contribution checker without GitHub or Lean."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().with_name("check_contribution.py")
MAIN = "LeanGeometry/Example.lean"
BRIDGE = "papers/Tosatti-KAWA/QinBridge"
MODULE = f"{BRIDGE}/Example.lean"


class ContributionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name) / "repo"
        self.repo.mkdir()
        # Do not inherit a caller's Git directory, index, hooks or signing settings.
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")

    def check(self, *args, ok=True):
        result = subprocess.run([sys.executable, "-B", SCRIPT, *args], cwd=self.repo,
                                env=self.env, capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, ok, (args, result.stdout, result.stderr))
        return result.stdout

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org", *args],
            cwd=self.repo, env=self.env, text=True).strip()

    def commit(self, path):
        file = self.repo / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text("fixture\n")
        self.git("add", "-A")
        self.git("commit", "-qm", path)
        return self.git("rev-parse", "HEAD")

    def report(self, revision, package=BRIDGE, **changes):
        record = dict(revision=revision, package=package, claim="Fixture claim", source="Spec",
                      author="Writer", reviewer="Reader", comparison="Checked", verdict="pass",
                      client="import Example", build="Built", tests="Passed", axioms="Standard")
        path = self.repo.parent / (Path(package).name + ".md")
        path.write_text("```json\n" + json.dumps({**record, **changes}) + "\n```\n")
        return path

    def test_plan_without_git(self):
        (self.repo / "README.md").touch()
        docs = self.check("--plan", "README.md")
        self.assertIn("CI only", docs)
        plan = self.check("--plan", MAIN, MODULE)
        # The common instructions also mention the target branch main.
        self.assertGreater(plan.count("main"), docs.count("main"))
        self.assertIn(BRIDGE, plan)
        (self.repo / "LeanGeometry").mkdir()
        for path in (self.repo / MAIN, "../Example.lean", "C:/Test.lean", "LeanGeometry"):
            with self.subTest(path=path):
                self.check("--plan", path, ok=False)

    def test_subdirectory_cannot_hide_library_changes(self):
        self.git("init", "-q")
        base = self.commit("README.md")
        self.commit(MAIN)
        self.commit("scripts/README.md")
        self.git("config", "diff.relative", "true")
        self.repo = self.repo / "scripts"
        self.assertIn("main needs independent review", self.check("--base", base, ok=False))

    def test_only_branch_changes_count(self):
        self.git("init", "-q")
        start = self.commit("README.md")
        base = self.commit(MAIN)
        self.git("checkout", "-q", "-b", "topic", start)
        self.commit("scripts/tool.py")
        self.check("--base", base)
        self.check("--base", "unknown-ref", ok=False)
        (self.repo / "README.md").write_text("edited\n")
        self.check("--base", base, ok=False)
        self.git("add", "README.md")
        self.check("--base", base, ok=False)
        self.git("restore", "--staged", "--worktree", "README.md")
        (self.repo / "untracked").touch()
        self.check("--base", base, ok=False)

    def test_current_package_report_required(self):
        self.git("init", "-q")
        base = self.commit("README.md")
        head = self.commit(MODULE)
        self.check("--base", base, ok=False)
        self.check("--base", base, "--report", self.report(base), ok=False)
        self.check("--base", base, "--report", self.report(head, tests="failed"), ok=False)
        self.check("--base", base, "--report", "missing.md", ok=False)
        self.check("--base", base, "--report", self.report(head))

    def test_move_requires_both_packages(self):
        self.git("init", "-q")
        base = self.commit(MODULE)
        (self.repo / MODULE).unlink()
        head = self.commit("papers/Other/Example.lean")
        old = self.report(head)
        new = self.report(head, "papers/Other")
        for report in (old, new):
            with self.subTest(report=report):
                self.check("--base", base, "--report", report, ok=False)
        self.check("--base", base, "--report", old, "--report", new)


if __name__ == "__main__":
    unittest.main()
