"""Protect the assumptions behind the CI shortcuts without installing Lean."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

if __package__:
    from . import ci_scope
else:
    import ci_scope


class BuildTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # The deployed selector and collector independently check transitions.
        # Validate the final tracked set here, including on later ordinary pushes.
        root = Path(__file__).resolve().parents[1]
        manifest = root / ci_scope.retirement.MANIFEST
        cls.retired = json.loads(manifest.read_bytes()) if manifest.exists() else {}

    def test_ci_cache_fetch_ignores_inherited_overrides(self):
        # Stop at the fetch. No toolchain, packages or network needed.
        root = Path(__file__).resolve().parents[1]
        overrides = {"MATHLIB_CACHE_GET_URL": "https://example.invalid",
                     "MATHLIB_CACHE_BASE_URL": "https://example.invalid",
                     "MATHLIB_CACHE_FROM": "forks", "MATHLIB_CACHE_REPO_SCOPE": "a" * 40}
        with tempfile.TemporaryDirectory() as temp:
            # Stop before any project-specific build. Use the same path after retirement.
            for name in ("lean", "lake", "python3"):
                stub = Path(temp) / name
                if name == "python3":
                    stub.write_text("#!/bin/sh\nexit 0\n")
                else:
                    stub.write_text('#!/bin/sh\n[ "$1" = --version ] && exit 0\necho "$@"\nenv | grep "^MATHLIB_CACHE_"\nexit 17\n')
                stub.chmod(0o700)
            env = dict(overrides, PATH=temp + os.pathsep + os.environ["PATH"])
            run = subprocess.run(["bash", "scripts/ci_project.sh", "."],
                                 cwd=root, env=env, capture_output=True, text=True)
        self.assertEqual(run.returncode, 17, run.stderr)
        self.assertIn("exe mathlib/cache --cache-from=master get", run.stdout.splitlines())
        for name in overrides:
            self.assertNotIn(name + "=", run.stdout)

    def test_retired_papers_have_no_ci_build_route(self):
        root = Path(__file__).resolve().parents[1]
        for name in (ci_scope.BRIDGE, ci_scope.KAWA):
            if name not in self.retired:
                continue
            with self.subTest(package=name):
                run = subprocess.run(["/bin/bash", "scripts/ci_project.sh", name],
                                     cwd=root, capture_output=True, text=True, env={"PATH": ""})
                self.assertEqual(run.returncode, 1)
                self.assertEqual(run.stderr.strip(), f"No active CI project at {name}")

    def test_deployed_auditor_covers_current_library_and_all_adapter_roots(self):
        root = Path(__file__).resolve().parents[1]
        data = json.loads((root / "docs/upstreams.json").read_bytes())
        vendors = data["vendored"]
        vendors["openga"]["maintained"].append("OpenGALib.NewResult")
        modules = sorted(m for v in vendors.values() if v["status"] == "adopted" for m in v["maintained"])
        with (patch.object(ci_scope.retirement, "Tree") as tree,
              patch.object(subprocess, "run") as run,
              patch.object(subprocess, "check_output", return_value="external log") as output):
            tree.return_value.registry = self.retired
            tree.return_value.json.return_value = data
            ci_scope.audit_current("merge")
            tree.assert_called_once_with(ci_scope.git, "merge")
            driver = Path(ci_scope.__file__).with_name("LibraryAxioms.lean")
            lean = ["lake", "env", "lean", "-DwarningAsError=true", "--run", driver]
            build, audit, verify = run.call_args_list
            self.assertEqual(build.args[0], ["lake", "build", "--wfail", *("+" + m for m in modules)])
            self.assertEqual(audit.args[0], lean)
            output.assert_called_once_with([*lean, "--external", *modules], text=True)
            self.assertEqual(verify.args[0], [sys.executable, "-B", "scripts/check_external.py", "--built-audit"])
            self.assertEqual(verify.kwargs["input"], "external log")
            self.assertTrue(all(c.kwargs["check"] for c in run.call_args_list))
            run.reset_mock()
            for owner in ci_scope.retirement.ADAPTERS:
                slug = self.retired[owner]["destination"].split("/")[1]
                required = self.retired[owner]["modules"][-1]
                vendors[slug]["maintained"].remove(required)
                with self.subTest(owner=owner), self.assertRaisesRegex(ValueError, owner):
                    ci_scope.audit_current("merge")
                vendors[slug]["maintained"].append(required)
            run.assert_not_called()

    def test_tracked_papers_have_ci_coverage(self):
        # An unknown change can select ALL, but ALL only covers registered projects.
        files = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "papers"],
            cwd=Path(__file__).resolve().parents[1], text=True,
        )
        papers = {str(Path(f).parent) for f in files.split("\0")
                  if Path(f).name in {"lakefile.toml", "lakefile.lean"}}
        self.assertEqual(papers, ci_scope.ALL - {ci_scope.ROOT} - self.retired.keys(),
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
            if package in self.retired:
                continue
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
            if project in self.retired:
                continue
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
            (ci_scope.ROOT, {"DifferentialGeometry": "external/differential-geometry",
                             "OpenGALib": "external/openga", "FormalPapers": "external/paperlib",
                             "RemovableSingularityLean": "external/removable-singularity",
                             "gmt_foundations": "external/gmt-foundations"}),
            (ci_scope.KAWA, {}),
            (ci_scope.BRIDGE, {"KAWA": ".."}),
        ]:
            if project in self.retired:
                continue
            if project == ci_scope.ROOT:
                for name, path in list(paths.items()):
                    if path in self.retired:
                        dest, replacement = ci_scope.retirement.SUCCESSORS[path]
                        del paths[name]
                        paths[replacement] = dest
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

    def test_complete_raw_diff_required(self):
        doc = b":100644 100644 " + b"a"*40 + b" " + b"b"*40 + b" M\0README.md\0"
        self.assertEqual(ci_scope.parse_diff(doc).projects, set())
        for raw in (b"broken", doc[:-1], doc + doc, doc + b"extra\0", doc.replace(b"M\0", b"R100\0"),
                    doc.replace(b"README.md", b""), doc.replace(b"100644", b"000000"),
                    doc.replace(b"a"*40, b"0"*40), doc.replace(b"100644", b"999999")):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                ci_scope.parse_diff(raw)
        with patch.object(ci_scope, "git", side_effect=[doc, b"README.md\0missing.lean\0"]):
            with self.assertRaisesRegex(ValueError, "disagree"):
                ci_scope.changes("first", "second")

    def test_unverified_history_never_omits_lean(self):
        self.assertEqual(ci_scope.scope("push", None, "tip", None), ci_scope.ALL)
        self.assertEqual(ci_scope.scope("other", "base", "tip", None), ci_scope.ALL)
        with self.assertRaises(ValueError):
            ci_scope.scope("pull_request", "base", "merge", None)
