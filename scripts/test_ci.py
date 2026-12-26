"""Protect the assumptions behind the CI shortcuts without installing Lean."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib
import unittest
from unittest.mock import patch

if __package__:
    from . import ci_scope
else:
    import ci_scope


class BuildTests(unittest.TestCase):
    def test_ci_cache_fetch_ignores_inherited_overrides(self):
        # Stop at the fetch. No toolchain, packages or network needed.
        root = Path(__file__).resolve().parents[1]
        overrides = {"MATHLIB_CACHE_GET_URL": "https://example.invalid",
                     "MATHLIB_CACHE_BASE_URL": "https://example.invalid",
                     "MATHLIB_CACHE_FROM": "forks", "MATHLIB_CACHE_REPO_SCOPE": "a" * 40}
        with tempfile.TemporaryDirectory() as temp:
            for name in ("lean", "lake"):
                stub = Path(temp) / name
                stub.write_text('#!/bin/sh\n[ "$1" = --version ] && exit 0\necho "$@"\nenv\nexit 17\n')
                stub.chmod(0o700)
            env = dict(overrides, PATH=temp + os.pathsep + os.environ["PATH"])
            run = subprocess.run(["bash", "scripts/ci_project.sh", ci_scope.KAWA],
                                 cwd=root, env=env, capture_output=True, text=True)
        self.assertEqual(run.returncode, 17, run.stderr)
        self.assertIn("exe mathlib/cache --cache-from=master get", run.stdout.splitlines())
        for name in overrides:
            self.assertNotIn(name + "=", run.stdout)

    def test_tracked_papers_have_ci_coverage(self):
        # An unknown change can select ALL, but ALL only covers registered projects.
        files = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "papers"],
            cwd=Path(__file__).resolve().parents[1], text=True,
        )
        papers = {str(Path(f).parent) for f in files.split("\0")
                  if Path(f).name in {"lakefile.toml", "lakefile.lean"}}
        self.assertEqual(papers, ci_scope.ALL - {ci_scope.ROOT},
                         "Check paper selection, downstream tests and the independent audit")

    def test_joint_build_covers_default_targets_and_test_driver(self):
        # Lake 4.36 Package.test builds a library driver. A script/executable
        # driver would need to be run, even if the library still existed.
        root = Path(__file__).resolve().parents[1]
        for package, library, tests in [
            (".", "LeanGeometry", "LeanGeometryTests"),
            (ci_scope.KAWA, "KAWALecture", "KAWATest"),
            (ci_scope.BRIDGE, "KawaQin", "KawaQinTests"),
        ]:
            with self.subTest(package=package):
                directory = root / package
                self.assertFalse((directory / "lakefile.lean").exists())
                config = tomllib.loads((directory / "lakefile.toml").read_text())
                self.assertIn(library, config["defaultTargets"])
                self.assertEqual(config["testDriver"], tests)
                self.assertFalse(config.get("testDriverArgs"))
                libs = {lib["name"]: lib for lib in config["lean_lib"]}
                for name in (library, tests):
                    self.assertIn("leanArts", libs[name].get("defaultFacets", ["leanArts"]))
                self.assertNotIn(tests, {e["name"] for e in config.get("lean_exe", [])})

    def test_starter_shares_pins_and_options_but_not_library_outputs(self):
        root = Path(__file__).resolve().parents[1]
        main = tomllib.loads((root / "lakefile.toml").read_text())
        starter = tomllib.loads((root / "examples/starter/mathlib.toml").read_text())
        self.assertEqual(starter["require"], [{"name": "mathlib"}])
        for key in ("name", "leanOptions", "manifestFile", "packagesDir"):
            self.assertEqual(starter.get(key), main.get(key), key)
        self.assertNotEqual((root / starter["buildDir"]).resolve(),
                            (root / main.get("buildDir", ".lake/build")).resolve())

    def test_paper_lock_matches_direct_git_requirements(self):
        root = Path(__file__).resolve().parents[1]
        for project in [ci_scope.KAWA, ci_scope.BRIDGE]:
            directory = root / project
            config = tomllib.loads((directory / "lakefile.toml").read_text())
            lock = json.loads((directory / "lake-manifest.json").read_text())["packages"]
            direct = {p["name"]: p for p in lock if not p["inherited"]}
            self.assertEqual(set(direct), {p["name"] for p in config["require"]})
            for req in config["require"]:
                if "git" in req:
                    dep = direct[req["name"]]
                    self.assertEqual(dep["url"], req["git"])
                    self.assertEqual(dep["inputRev"], req["rev"])
                    if len(req["rev"]) == 40:
                        self.assertEqual(dep["rev"], req["rev"])

    def test_paper_dependency_direction(self):
        # This is why a parent source change includes the bridge and not vice versa.
        root = Path(__file__).resolve().parents[1]
        for project, paths in [
            (ci_scope.ROOT, {"QinCompat": "compat/qin", "OpenGACompat": "compat/openga"}),
            (ci_scope.KAWA, {}),
            (ci_scope.BRIDGE, {"KAWA": ".."}),
        ]:
            with self.subTest(project=project):
                directory = root / project
                config = tomllib.loads((directory / "lakefile.toml").read_text())
                locked = json.loads((directory / "lake-manifest.json").read_text())["packages"]
                self.assertEqual({p["name"]: p["path"] for p in config["require"] if "path" in p},
                                 paths)
                self.assertEqual({p["name"]: p["dir"] for p in locked if p["type"] == "path"},
                                 paths)
                self.assertEqual(len({p["name"] for p in locked}), len(locked))
                for dep in locked:
                    if dep["type"] != "path":
                        self.assertEqual(dep["type"], "git")
                        self.assertRegex(dep["rev"], r"^[a-f0-9]{40}$")


class ScopeTests(unittest.TestCase):
    doc = b":100644 100644 123 456 M\0README.md\0"

    def test_only_known_regular_prose_files(self):
        template = b":000000 100644 000 123 A\0.github/PULL_REQUEST_TEMPLATE.md\0"
        with patch.object(ci_scope.subprocess, "check_output",
                          side_effect=["merge base head", template, template + self.doc]) as git:
            self.assertEqual(ci_scope.scope("pull_request", "base", "merge", "head"), set())
            self.assertIn("--merge-base", git.call_args_list[1].args[0])
            self.assertNotIn("--merge-base", git.call_args_list[2].args[0])
        with patch.object(ci_scope.subprocess, "check_output", side_effect=["tip base", self.doc]):
            self.assertEqual(ci_scope.scope("push", "base", "tip", None), set())

    def test_library_and_consumer_are_not_symmetric(self):
        paper, bridge = ci_scope.KAWA, ci_scope.BRIDGE
        for file in ("LeanWorkspace/KAWA.lean", "KAWANegative.lean", "scripts/check.py",
                     "lakefile.toml", "lake-manifest.json"):
            self.assertEqual(ci_scope.projects(f"{paper}/{file}"), {paper, bridge})
        for file in ("KAWATest.lean", "checks/inspect.txt", "review/client.txt", "docs/edges.tsv"):
            self.assertEqual(ci_scope.projects(f"{paper}/{file}"), {paper})
        for file in ("KawaQin.lean", "checks/inspect.txt", "KawaQinTests.lean", "lean-toolchain"):
            self.assertEqual(ci_scope.projects(f"{bridge}/{file}"), {bridge})
        self.assertEqual(ci_scope.projects(paper + "/docs/qin-axioms.tsv"), {bridge})
        self.assertEqual(ci_scope.projects("compat/qin/prepare.py"), {"."})
        self.assertEqual(ci_scope.projects("examples/starter/GeometryStarter.lean"), {"."})
        for path in (".github/workflows/lean.yml", "scripts/ci_scope.py", "scripts/ci_project.sh", "unknown"):
            self.assertEqual(ci_scope.projects(path), ci_scope.ALL)

    def test_union_of_proposed_and_merged_projects(self):
        def change(path):
            return self.doc.replace(b"README.md", path.encode())

        proposed = change(ci_scope.BRIDGE + "/KawaQin.lean")
        merged = change(ci_scope.KAWA + "/checks/test.txt") + change("LeanGeometry.lean")
        with patch.object(ci_scope.subprocess, "check_output",
                          side_effect=["merge base head", proposed, merged]):
            self.assertEqual(ci_scope.scope("pull_request", "base", "merge", "head"), ci_scope.ALL)

    def test_unknown_mixed_or_incomplete_changes_get_root_checks(self):
        for raw in (b"", b"broken", self.doc[:-1], self.doc.replace(b"100644", b"120000"),
                    self.doc * 400 + b":100644 000000 123 000 D\0Old.lean\0",
                    self.doc + self.doc.replace(b"README.md", b"docs/knowledge-map.md"),
                    self.doc.replace(b"README.md", b"weird\nREADME.md"),
                    self.doc.replace(b"README.md", b"scripts/analyze.py")):
            with self.subTest(raw=raw[-54:]), patch.object(ci_scope.subprocess, "check_output",
                                                          side_effect=["tip base", raw]):
                self.assertIn(ci_scope.ROOT, ci_scope.scope("push", "base", "tip", None))

    def test_unverified_history_never_omits_lean(self):
        for actual in ("other base head", "merge base", "merge other head", "merge base old",
                       ci_scope.subprocess.CalledProcessError(128, "git")):
            with patch.object(ci_scope.subprocess, "check_output", side_effect=[actual]):
                self.assertEqual(ci_scope.scope("pull_request", "base", "merge", "head"), ci_scope.ALL)
        self.assertEqual(ci_scope.scope("push", None, "tip", None), ci_scope.ALL)
        self.assertEqual(ci_scope.scope("other", "base", "tip", None), ci_scope.ALL)
