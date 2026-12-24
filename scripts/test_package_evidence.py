"""Synthetic package records shared by the offline local and PR tests."""

import hashlib
import json
import unittest

if __package__:
    from . import package_evidence
else:
    import package_evidence


def make_report(review, package, log=b"fixture", **changes):
    record = dict(review, package=package, log_sha256=hashlib.sha256(log).hexdigest(),
                  build={"command": "lake build --wfail", "exit": 0},
                  tests={"command": "lake test --wfail", "exit": 0},
                  client={"command": "lake env lean Client.lean", "exit": 0},
                  axioms={"command": "lake env lean Audit.lean", "exit": 0, "used": ["propext"]})
    return "```json\n" + json.dumps({**record, **changes}) + "\n```"


HEAD = "b" * 40
REVIEW = dict(revision=HEAD, claim="Fixture", source="Specification", author="Author",
              reviewer="Reader", verdict="pass", comparison="Checked an example.")


class PackageEvidenceTests(unittest.TestCase):
    def test_complete_report(self):
        for package in (".", "examples/starter", "papers/Tosatti-KAWA/QinBridge"):
            report = make_report(REVIEW, package, log=b"test\r\n",
                                 axioms={"command": "check", "exit": 0, "used": []})
            record = package_evidence.parse(report, HEAD)
            self.assertEqual(record["package"], package)
            self.assertEqual(record["log_sha256"], hashlib.sha256(b"test\r\n").hexdigest())

    def test_ambiguous_reports(self):
        report = make_report(REVIEW, ".")
        for bad in (report + "\n" + report, "text\n" + report,
                    report.replace('"verdict":', '"verdict": "fail", "verdict":'),
                    report.replace('"exit":', '"exit": 1, "exit":', 1)):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                package_evidence.parse(bad, HEAD)

    def test_invalid_scope(self):
        for path in (None, "", "main", "../x", "/x", "x//y", "x/.", "x/../y", "x/", "C:/x", "x\\y"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                package_evidence.parse(make_report(REVIEW, path), HEAD)

    def test_incomplete_or_failed_evidence(self):
        for changes in (dict(log=b""), dict(log_sha256=None), dict(log_sha256="A" * 64), dict(log_sha256="a" * 63),
                        dict(revision="a" * 40), dict(reviewer="author"), dict(verdict="pending"),
                        dict(build="Build failed"), dict(tests={"exit": 0, "command": "  "}),
                        dict(client={"exit": 0, "command": "lean", "status": "failed"})):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                package_evidence.parse(make_report(REVIEW, ".", **changes), HEAD)
        for status in (1, -1, False, 0.0, "0", None):
            check = {"command": "test", "exit": status}
            with self.subTest(status=status), self.assertRaises(ValueError):
                package_evidence.parse(make_report(REVIEW, ".", tests=check), HEAD)
        for used in ("propext", [None], [[]], ["propext", "sorryAx"], ["unknown"]):
            check = {"command": "audit", "exit": 0, "used": used}
            with self.subTest(used=used), self.assertRaises(ValueError):
                package_evidence.parse(make_report(REVIEW, ".", axioms=check), HEAD)
