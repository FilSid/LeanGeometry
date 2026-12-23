"""Protect the assumptions behind the CI shortcuts without installing Lean."""

from pathlib import Path
import tomllib
import unittest
from unittest.mock import patch

if __package__:
    from . import ci_scope
else:
    import ci_scope


class BuildTests(unittest.TestCase):
    def test_joint_build_covers_default_targets_and_test_driver(self):
        # Lake 4.36 Package.test builds a library driver. A script/executable
        # driver would need to be run, even if the library still existed.
        root = Path(__file__).resolve().parents[1]
        self.assertFalse((root / "lakefile.lean").exists())
        config = tomllib.loads((root / "lakefile.toml").read_text())
        self.assertEqual(config["defaultTargets"], ["LeanGeometry"])
        self.assertEqual(config["testDriver"], "LeanGeometryTests")
        self.assertFalse(config.get("testDriverArgs"))
        names = {lib["name"] for lib in config["lean_lib"]}
        self.assertTrue({"LeanGeometry", "LeanGeometryTests"} <= names)
        self.assertNotIn(config["testDriver"], {e["name"] for e in config.get("lean_exe", [])})


class ScopeTests(unittest.TestCase):
    doc = b":100644 100644 123 456 M\0README.md\0"

    def test_only_known_regular_prose_files(self):
        template = b":000000 100644 000 123 A\0.github/PULL_REQUEST_TEMPLATE.md\0"
        with patch.object(ci_scope.subprocess, "check_output",
                          side_effect=["merge base head", template, template + self.doc]) as git:
            self.assertEqual(ci_scope.scope("pull_request", "base", "merge", "head"), "docs")
            self.assertIn("--merge-base", git.call_args_list[1].args[0])
            self.assertNotIn("--merge-base", git.call_args_list[2].args[0])
        with patch.object(ci_scope.subprocess, "check_output", side_effect=["tip base", self.doc]):
            self.assertEqual(ci_scope.scope("push", "base", "tip", None), "docs")

    def test_unknown_mixed_or_incomplete_changes_get_full_checks(self):
        for raw in (b"", b"broken", self.doc[:-1], self.doc.replace(b"100644", b"120000"),
                    self.doc * 400 + b":100644 000000 123 000 D\0Old.lean\0",
                    self.doc + self.doc.replace(b"README.md", b"docs/knowledge-map.md"),
                    self.doc.replace(b"README.md", b"weird\nREADME.md"),
                    self.doc.replace(b"README.md", b"scripts/analyze.py")):
            with self.subTest(raw=raw[-54:]), patch.object(ci_scope.subprocess, "check_output",
                                                          side_effect=["tip base", raw]):
                self.assertEqual(ci_scope.scope("push", "base", "tip", None), "full")

    def test_unverified_history_never_omits_lean(self):
        for actual in ("other base head", "merge base", "merge other head", "merge base old",
                       ci_scope.subprocess.CalledProcessError(128, "git")):
            with patch.object(ci_scope.subprocess, "check_output", side_effect=[actual]):
                self.assertEqual(ci_scope.scope("pull_request", "base", "merge", "head"), "full")
        self.assertEqual(ci_scope.scope("push", None, "tip", None), "full")
        self.assertEqual(ci_scope.scope("other", "base", "tip", None), "full")
