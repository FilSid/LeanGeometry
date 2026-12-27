"""Offline checks for the temporary P8 reader. No GitHub actions are started."""

import json
from pathlib import Path
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import check_p8_rehearsal as pre
else:
    import check_p8_rehearsal as pre


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        where = tempfile.TemporaryDirectory()
        self.addCleanup(where.cleanup)
        self.directory = Path(where.name)
        self.options = SimpleNamespace(main="a"*40, head="b"*40, run=91, attempt=2, mode="smoke",
                                       workflow_sha256="0"*64)
        self.run = dict(id=91, run_attempt=2, path=pre.WORKFLOW, event="push",
                        repository=dict(full_name=pre.REPO), head_repository=dict(full_name=pre.REPO),
                        head_branch=pre.BRANCH, head_sha=self.options.head,
                        status="completed", conclusion="success")
        self.jobs = [dict(name=name, id=i, run_attempt=2, run_id=91, head_sha=self.options.head,
                          status="completed", conclusion="success") for i, name in enumerate(pre.STEPS)]

    def reject(self, expected):
        (self.directory / "run.json").write_text(json.dumps(self.run))
        (self.directory / "jobs.json").write_text(json.dumps(dict(total_count=3, jobs=self.jobs)))
        with self.assertRaisesRegex(ValueError, expected):
            pre.check(self.options, self.directory)

    def test_missing_job(self):
        self.jobs.pop()
        self.reject("missing job")

    def test_mixed_attempt(self):
        self.jobs[1]["run_attempt"] = 1
        self.reject("mixed attempts")

    def test_stale_head(self):
        self.run["head_sha"] = "f"*40
        self.reject("Wrong revision")

    def test_unreviewed_workflow(self):
        with patch.object(pre, "git", return_value=b"[p8:w3] edited"):
            self.reject("Unreviewed workflow")

    def test_echo_alone_or_incomplete_log(self):
        log = (b"Current runner version: 'test'\n##[group]GITHUB_TOKEN Permissions\n"
               b"Metadata: read\nContents: read\n##[endgroup]\necho done\ndone\n"
               b"Cleaning up orphan processes\n")
        pre.check_log(log, ["done"], ["echo done"])
        for changed in (log.replace(b"\ndone\n", b"\n"), log.replace(b"echo done", b"echo pass"),
                        log.replace(b"Contents: read", b"Contents: write"), log[10:], log[:-20]):
            with self.assertRaises(ValueError):
                pre.check_log(changed, ["done"], ["echo done"])
