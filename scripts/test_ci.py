"""Protect the assumptions behind the CI shortcuts without installing Lean."""

from pathlib import Path
import tomllib
import unittest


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
