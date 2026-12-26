"""Local cumulative preflight using independent checkouts and real Git objects."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import preflight_pr_diff, pr_certificate, test_retirement
    from .test_package_evidence import make_report
    from .test_pr_certificate import HEAD, REVIEW, TARGET, main_report
else:
    import preflight_pr_diff
    import pr_certificate
    import test_retirement
    from test_package_evidence import make_report
    from test_pr_certificate import HEAD, REVIEW, TARGET, main_report


SCRIPTS = Path(__file__).resolve().parent
PAPER = "papers/Tosatti-KAWA"


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args]).decode().strip()


class PreflightTests(unittest.TestCase):
    def setUp(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                   GIT_AUTHOR_NAME="Fixture", GIT_COMMITTER_NAME="Fixture",
                   GIT_AUTHOR_EMAIL="test@example.org", GIT_COMMITTER_EMAIL="test@example.org")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.source, self.base, self.reader = (self.root / name for name in ("source", "base", "reader"))
        git(self.root, "init", "-q", "-b", "main", str(self.source))
        scripts = self.source / "scripts"
        scripts.mkdir()
        for name in ("acceptance", "ci_scope", "package_evidence", "pr_certificate", "retirement"):
            path = SCRIPTS / f"{name}.py"
            if path.exists():
                shutil.copy(path, scripts)
        self.common = self.commit(self.source)
        for path in (self.base, self.reader):
            git(self.source, "worktree", "add", "-q", "--detach", str(path))

        # Advance the base separately. The proposal must still be compared to
        # the common ancestor. None of its Python files may be imported.
        (self.base / "base-only.txt").write_text("base")
        self.target = self.commit(self.base)
        (scripts / "pr_certificate.py").write_text("raise RuntimeError('untrusted ref imported')")
        (self.source / "LeanGeometry.lean").write_text("-- fixture")
        client = self.source / PAPER / "checks" / "test.txt"
        client.parent.mkdir(parents=True)
        client.write_text("fixture")
        self.head = self.commit(self.source)
        self.cmd = [sys.executable, "-I", str(SCRIPTS / "preflight_pr_diff.py"),
                    "--base", self.target, "--head", "HEAD",
                    "--trusted-base", self.base, "--trusted-reader", self.reader]

    @staticmethod
    def commit(path):
        git(path, "add", ".")
        git(path, "commit", "-qm", "fixture")
        return git(path, "rev-parse", "HEAD")

    def run_tool(self, *extra, status=0):
        result = subprocess.run([*self.cmd, *extra], cwd=self.source, capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result)
        return json.loads(result.stdout)

    def test_repeatable_isolated_merge(self):
        first = self.run_tool()
        git(self.source, "replace", self.head, self.common)
        with patch.dict(os.environ, GIT_DIR=str(self.root / "absent"), GIT_AUTHOR_DATE="invalid"):
            second = self.run_tool()
        self.assertEqual(first["merge_base"], self.common)
        self.assertEqual(first["paths"], 3)
        for key in ("local_merge", "tree", "name_status_sha256", "readers"):
            self.assertEqual(first[key], second[key])
        self.assertNotEqual(first["tree"], git(self.source, "--no-replace-objects", "rev-parse", "HEAD^{tree}"))
        for reader in first["readers"]:
            self.assertEqual(reader["status"], "scope only")
            self.assertEqual(reader["raw_pr"]["paths"], 3)
            self.assertEqual(reader["raw_merge"]["paths"], 3)
            self.assertEqual(reader["scopes"], ["main", PAPER])
            self.assertEqual(reader["projects"], [".", PAPER])
        self.assertNotEqual(subprocess.run(["git", "cat-file", "-e", first["local_merge"]],
                                          cwd=self.source).returncode, 0)
        for path in (self.source, self.base, self.reader):
            self.assertEqual(git(path, "--no-replace-objects", "status", "--porcelain"), "")

    def test_checked_reports_omissions_and_mismatched_log(self):
        (self.root / "certificates").mkdir()
        (self.root / "packages").mkdir()
        (self.root / "certificates/main.md").write_text(main_report().replace(HEAD, self.head))
        (self.root / "claims.txt").write_text(TARGET + "\n")
        report = self.root / "packages/paper.md"
        report.write_text(make_report(dict(REVIEW, revision=self.head), PAPER))
        log = report.with_suffix(".log")
        log.write_bytes(b"fixture")
        for reader in self.run_tool("--evidence", self.root)["readers"]:
            self.assertEqual(reader["evidence"]["rejected_omissions"],
                             dict(scopes=["main", PAPER], reports=["certificates/main.md", "packages/paper.md"],
                                  claim_coverage=1, logs=1, empty_claim_list=True))
        shutil.copy(self.root / "certificates/main.md", self.root / "certificates/other.md")
        for reader in self.run_tool("--evidence", self.root)["readers"]:
            self.assertEqual(reader["evidence"]["individually_redundant_reports"],
                             ["certificates/main.md", "certificates/other.md"])
        log.write_bytes(b"changed")
        for reader in self.run_tool("--evidence", self.root, status=1)["readers"]:
            self.assertIn("mismatched log", reader["reason"])
        report.unlink()
        for reader in self.run_tool("--evidence", self.root, status=1)["readers"]:
            self.assertIn(PAPER, reader["reason"])

    def test_rejected_reader_does_not_hide_other_results(self):
        (self.reader / "scripts/ci_scope.py").write_text("raise RuntimeError('dirty reader imported')")
        results = self.run_tool("--trusted-reader", self.base, status=1)["readers"]
        self.assertEqual([r["status"] for r in results], ["scope only", "rejected", "scope only"])
        self.assertIn("clean trusted reader", results[1]["reason"])
        result = self.run_tool("--trusted-base", self.reader, status=1)
        self.assertIn("requested base", result["readers"][0]["reason"])

    def test_bad_retirement_log_even_with_matching_digest(self):
        old = test_retirement.OPENGA
        entry = dict(destination="external/openga", modules=["OpenGALib.Live"],
                     probe="OpenGALib.Live::OpenGALib.live", declarations={},
                     tests=["LeanGeometryTests.Live"], client="test/independent/Live.lean")
        diff = pr_certificate.ci_scope.Diff({}, set(), {old: entry})
        scopes = pr_certificate.evidence_scopes(diff)
        (self.root / "claims.txt").write_text("")
        directory = self.root / "packages"
        directory.mkdir()
        for key, report in test_retirement.reports_for(self.head, diff.retirements).items():
            path = directory / ("old.md" if key == old else "new.md")
            path.write_text(report)
            log = test_retirement.log_for(self.head, key, entry)
            path.with_suffix(".log").write_bytes(log)

        def check():
            preflight_pr_diff.check_evidence(pr_certificate, diff, scopes, self.head,
                                             *preflight_pr_diff.read_evidence(self.root))

        check()
        original = (directory / "old.log").read_bytes()
        changed = original.replace(b"Exit 0", b"Exit 1", 1)
        (directory / "old.log").write_bytes(changed)
        report = directory / "old.md"
        report.write_text(report.read_text().replace(hashlib.sha256(original).hexdigest(),
                                                     hashlib.sha256(changed).hexdigest()))
        with self.assertRaisesRegex(ValueError, "retirement log"):
            check()

    def test_incomplete_history_and_merge_conflict(self):
        shallow = self.root / "shallow"
        git(self.root, "clone", "-q", "--depth=1", self.source.as_uri(), str(shallow))
        result = subprocess.run(self.cmd, cwd=shallow, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("full Git history", result.stderr)
        (self.source / "base-only.txt").write_text("conflict")
        self.commit(self.source)
        result = subprocess.run(self.cmd, cwd=self.source, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("git merge-tree failed", result.stderr)
