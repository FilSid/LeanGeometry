"""Regression checks for the main-library certificate. Run with unittest discover."""

from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import acceptance
else:
    import acceptance


class CertificateTests(unittest.TestCase):
    def setUp(self):
        self.review = dict(
            revision="a" * 40, claim="Density one at the given point", source="Test specification",
            author="Writer", reviewer="Reader", comparison="Tested density, no existence claim.",
            verdict="pass", module="LeanGeometry.GMT.Rectifiable.Density",
            declarations=["LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt"],
        )
        self.calls = []

    def issue(self, fail=None, dirty=False, **changes):
        def run(*command, source=None):
            self.calls.append((command, source))
            if command == fail or (fail == "client" and source is not None):
                raise ValueError("failed")
            if command[:2] == ("git", "rev-parse"):
                return "a" * 40
            if command[:2] == ("git", "status"):
                return " M changed.lean" if dirty and len(self.calls) > 2 else ""
            return "sample output"

        with tempfile.TemporaryDirectory() as d, patch.object(acceptance, "run", run):
            path = Path(d) / "review.json"
            path.write_text(json.dumps({**self.review, **changes}))
            out = StringIO()
            with redirect_stdout(out), redirect_stderr(StringIO()):
                code = acceptance.main([str(path)])
            self.assertEqual(code == 0, "**READY FOR FORMAL ACCEPTANCE**" in out.getvalue())
            self.assertEqual(code != 0, "**NOT READY**" in out.getvalue())
            return code

    def test_complete_review(self):
        self.assertEqual(self.issue(), 0)
        self.assertEqual([c[0] for c in self.calls[2:-3]], list(acceptance.CHECKS))
        self.assertIn("import " + self.review["module"], self.calls[-3][1])
        for check in ("assert_no_sorry ", "#print axioms ", "#print sig "):
            self.assertIn(check + self.review["declarations"][0], self.calls[-3][1])

    def test_incomplete_evidence(self):
        for bad in (dict(reviewer="writer"), dict(revision="b" * 40), dict(verdict="pending"),
                    dict(source="<source>"), dict(comparison=""), dict(declarations=[]),
                    dict(declarations=["LeanGeometry.a\n#eval 1"]), dict(module="Mathlib"),
                    dict(module="LeanGeometry.MissingSource"), dict(dirty=True)):
            with self.subTest(bad=bad):
                self.assertNotEqual(self.issue(**bad), 0)

    def test_failed_checks(self):
        for command in (*acceptance.CHECKS, "client"):
            with self.subTest(command=command):
                self.assertNotEqual(self.issue(fail=command), 0)


if __name__ == "__main__":
    unittest.main()
