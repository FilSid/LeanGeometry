"""Exercise the local contribution checker without GitHub or Lean."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import check_contribution
    from .test_package_evidence import make_report
    from .test_pr_certificate import HEAD, TARGET, main_report
else:
    import check_contribution
    from test_package_evidence import make_report
    from test_pr_certificate import HEAD, TARGET, main_report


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
        self.log = self.repo.parent / "log.txt"
        self.log.write_bytes(b"fixture")
        # Do not inherit a caller's Git directory, index, hooks or signing settings.
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")

    def check(self, *args, ok=True):
        result = subprocess.run([sys.executable, "-B", SCRIPT, *args], cwd=self.repo,
                                env=self.env, capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, ok, (args, result.stdout, result.stderr))
        if not ok and "--base" in args:
            self.assertNotIn("Claim:", result.stdout)
            self.assertNotIn("PR body", result.stdout)
            self.assertIn("NOT READY", result.stderr)
            self.assertIn("AGENTS.md", result.stderr)
            self.assertIn("CONTRIBUTING.md#before-opening-a-pr", result.stderr)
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
        record = dict(revision=revision, claim="Fixture claim", source="Spec",
                      author="Writer", reviewer="Reader", comparison="Checked", verdict="pass")
        path = self.repo.parent / (Path(package).name + ".md")
        path.write_text(make_report(record, package, **changes) + "\n")
        return path

    def test_claims_distinguish_reuse_from_local_results(self):
        for key in ("CovariantDerivative.trivial_contMDiff",
                    "LeanGeometry.Imports.Riemannian::norm_tangentSpace_vectorSpace"):
            self.assertIn("Planned target: " + key, self.check("--plan", MAIN, "--expect", key))
        for key in ("Mathlib.Init::X", "::x", "LeanGeometry::", "LeanGeometry::X::Y"):
            self.check("--plan", MAIN, "--expect", key, ok=False)

    def test_plan_without_git(self):
        (self.repo / "README.md").touch()
        docs = self.check("--plan", "README.md")
        self.assertIn("No certificate required", docs)
        plan = self.check("--plan", MAIN, MODULE)
        # The common instructions also mention the target branch main.
        self.assertGreater(plan.count("main"), docs.count("main"))
        self.assertIn(BRIDGE, plan)
        target = "LeanGeometry.GMT.Varifold.weight_apply"
        preview = self.check("--plan", MAIN, "--expect", target)
        self.assertIn("Planned target: " + target, preview)
        self.assertNotIn("Claim:", preview)
        self.assertIn("Preview only", preview)
        self.assertNotIn("PR body", preview)
        self.check("--plan", MAIN, "--expect", "broken..name", ok=False)
        self.check("--plan", MAIN, "--replay", ok=False)
        (self.repo / "LeanGeometry").mkdir()
        for path in (self.repo / MAIN, "../Example.lean", "C:/Test.lean", "LeanGeometry"):
            with self.subTest(path=path):
                self.check("--plan", path, ok=False)

    def test_ordinary_library_scope_from_subdirectory_needs_no_reports(self):
        self.git("init", "-q")
        base = self.commit("README.md")
        self.commit(MAIN)
        self.commit("scripts/README.md")
        self.git("config", "diff.relative", "true")
        self.repo = self.repo / "scripts"
        plan = self.check("--plan", MAIN)
        current = self.check("--base", base)
        self.assertIn("2 path(s)", current)
        for output in (plan, current):
            self.assertIn("No certificate required", output)
            self.assertIn("independent review", output)
            for marker in ("--expect", "--replay", "acceptance.py", "Claim:"):
                self.assertNotIn(marker, output)
        body = self.log.parent / "body.md"
        body.write_text("Claim: choose a point.\nCertificate: example")
        self.assertIn("Draft uses", self.check("--base", base, "--body", body))
        body.write_text("x" * 65537)
        self.check("--base", base, "--body", body, ok=False)
        self.repo = self.repo.parent
        self.commit("lake-manifest.json")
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
        report = self.report(head)
        self.check("--base", base, "--report", report, ok=False)
        self.check("--base", base, "--report", report, "--log", self.log)
        self.log.write_bytes(b"changed")
        self.check("--base", base, "--report", report, "--log", self.log, ok=False)

    def test_expected_results_in_branch_check(self):
        self.git("init", "-q")
        base = self.commit("README.md")
        self.commit("lake-manifest.json")
        head = self.commit(MAIN)
        report = self.repo.parent / "main.md"
        report.write_text(main_report().replace(HEAD, head))
        args = ("--base", base, "--report", report)
        self.check("--base", base, "--expect", TARGET, ok=False)
        self.check(*args, ok=False)
        self.check(*args, "--expect", TARGET + "_extra", ok=False)
        self.check(*args, "--expect", TARGET, "--expect", TARGET + "_extra", ok=False)
        output = self.check(*args, "--expect", TARGET)
        self.assertLess(output.index("checks passed"), output.index("Claim: " + TARGET))

    def test_claim_inventory_and_draft(self):
        self.git("init", "-q")
        base = self.commit("README.md")
        self.commit("lakefile.toml")
        head = self.commit(MAIN)
        report = self.repo.parent / "main.md"
        report.write_text(main_report().replace(HEAD, head))
        extra = self.repo.parent / "other.md"
        extra.write_text(report.read_text().replace(TARGET, TARGET + "_extra"))
        args = ("--base", base, "--report", report, "--expect", TARGET)
        self.check(*args, "--expect", TARGET, ok=False)
        self.check("--plan", MAIN, "--expect", TARGET, "--expect", TARGET, ok=False)
        self.check(*args, "--report", extra, ok=False)
        self.check(*args, "--report", extra, "--expect", TARGET + "_extra")
        body = self.repo.parent / "body.md"
        valid = f"Claim: {TARGET}\nCertificate: https://github.com/owner/project/pull/7#issuecomment-1\n"
        for text in [valid.splitlines()[0], valid.replace(TARGET, TARGET + "_extra"), valid + valid,
                     valid.replace("github.com", "example.org"), "x" * 65536 + "\n" + valid]:
            body.write_text(text)
            self.check(*args, "--body", body, ok=False)
        body.write_text("x" * (65536 - len(valid) - 1) + "\n" + valid)
        self.assertIn("65536/65536", self.check(*args, "--body", body))
        report.write_text(report.read_text() + " " * 65536)
        self.check(*args, ok=False)

    def test_lock_only_preflight_calls_out_public_effects(self):
        self.git("init", "-q")
        base = self.commit("README.md")
        self.commit("lake-manifest.json")
        self.assertIn("docs/public-interface.md", self.check("--base", base))

    def test_replay_compares_actual_output(self):
        module = "LeanGeometry.GMT.Varifold.Basic"
        name = "LeanGeometry.GMT.Varifold.weight_apply"
        review = dict(revision="a" * 40, claim="Result", source="Spec", author="Writer", reviewer="Reader",
                      comparison="Checked", verdict="pass", module=module, declarations=[name],
                      client_output="expected", command="never run this")
        api = check_contribution.acceptance
        with patch.object(api, "check_revision"), patch.object(api, "run", return_value="expected") as run:
            check_contribution.replay_clients([review], review["revision"])
            self.assertIn("--no-build", run.call_args_list[0].args)
            self.assertEqual(run.call_args.kwargs["source"], api.public_client(module, [name]))
            run.return_value = "changed"
            with self.assertRaisesRegex(ValueError, "output differs"):
                check_contribution.replay_clients([review], review["revision"])

    def test_move_requires_both_packages(self):
        self.git("init", "-q")
        base = self.commit(MODULE)
        (self.repo / MODULE).unlink()
        head = self.commit("papers/Other/Example.lean")
        old = self.report(head)
        new = self.report(head, "papers/Other")
        for report in (old, new):
            with self.subTest(report=report):
                self.check("--base", base, "--report", report, "--log", self.log, ok=False)
        self.check("--base", base, "--report", old, "--report", new, "--log", self.log)


if __name__ == "__main__":
    unittest.main()
