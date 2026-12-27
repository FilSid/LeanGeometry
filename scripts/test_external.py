"""Offline controls for source inventories, use boundaries and acceptance scope."""

import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import check_external as ext, ci_scope, pr_certificate
else:
    import check_external as ext
    import ci_scope
    import pr_certificate


class JointImports(unittest.TestCase):
    def test_both_modes_and_orders(self):
        source = (ext.ROOT / "test/external/QinProviders.lean").read_text()
        clients = list(ext.joint_imports(source))
        self.assertEqual(len(clients), 4)
        self.assertEqual({(client.startswith("module"), client.index(ext.QIN_ENTRY) <
                           client.index("import TauCeti.")) for client in clients},
                         {(x, y) for x in (False, True) for y in (False, True)})
        for client in clients:
            self.assertEqual(client.count("#synth "), len(ext.INSTANCE_OUTPUT))
            tau = client.index("import TauCeti.Geometry.Manifold.VectorBundle.Section.Module")
            self.assertEqual(client.index(ext.QIN_LAPLACIAN) < tau, client.index(ext.QIN_ENTRY) < tau)


class SourceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name) / "upstream"
        self.root = Path(tmp.name) / "selected"
        self.root.mkdir()
        subprocess.run(["git", "init", "-q", self.repo], check=True)
        for name in ("A.lean", "B.lean"):
            (self.repo / name).write_text("import Init\n")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "source")
        self.info = {"scope": "selection", "revision": self.git("rev-parse", "HEAD"),
                     "local": ["LICENSE"]}
        (self.root / "LICENSE").write_text("test fixture")
        self.file = self.root / "A.lean"
        self.file.write_text("import Init\n")
        ext.verify_map(self.root, self.info, self.repo, True)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", self.repo, *args], text=True).strip()

    def test_replay_and_wrong_original(self):
        self.assertEqual(ext.verify_map(self.root, self.info, self.repo), {"A.lean", "LICENSE"})
        path = self.root / ext.MAP
        data = ext.read(path)
        data["files"]["A.lean"][0] = "0" * 40
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "Upstream mapping mismatch"):
            ext.verify_map(self.root, self.info, self.repo)

    def test_extra_or_missing_file(self):
        extra = self.root / "B.lean"
        extra.touch()
        with self.assertRaisesRegex(ValueError, "extra"):
            ext.verify_map(self.root, self.info)
        extra.unlink()
        self.file.unlink()
        with self.assertRaisesRegex(ValueError, "Missing"):
            ext.verify_map(self.root, self.info)

    def test_changed_source_and_missing_marker(self):
        self.file.write_text("import Lean\n")
        with self.assertRaisesRegex(ValueError, "Unrecorded modification"):
            ext.verify_map(self.root, self.info)
        with self.assertRaisesRegex(ValueError, "change notice"):
            ext.verify_map(self.root, self.info, self.repo, True)

    def test_full_snapshot_requires_exact_exclusions(self):
        self.info["scope"] = "snapshot"
        with self.assertRaisesRegex(ValueError, "omissions"):
            ext.verify_map(self.root, self.info, self.repo)
        self.info["removed"] = {"B.lean": "Replaced by official provider"}
        ext.verify_map(self.root, self.info, self.repo, True)
        self.info["removed"] = {}
        with self.assertRaisesRegex(ValueError, "removals"):
            ext.verify_map(self.root, self.info)

    def test_unrecognized_scope_and_lake_redirection(self):
        config = ('name = "Foo"\ndefaultTargets = ["Foo"]\nrequire = []\n'
                  '[leanOptions]\nautoImplicit = false\n'
                  '[[lean_lib]]\nname = "Foo"\nroots = ["Foo.A"]\n')
        info = dict(package="Foo", scope="selection", roots=["Foo"], maintained=["Foo.A"],
                    entries=["Foo.A"], dependencies=[], options={"autoImplicit": False})
        paths = {"Foo/A.lean"}
        def check(text, **overrides):
            (self.root / "lakefile.toml").write_text(text)
            return ext.support(self.root, info | overrides, paths, {})
        self.assertEqual(list(check(config)), ["Foo.A"])
        with self.assertRaisesRegex(ValueError, "scope"):
            check(config, scope="selectoin")
        for k in ("srcDir", "buildDir", "moreLeanArgs"):
            with self.subTest(k=k), self.assertRaisesRegex(ValueError, "package settings"):
                check(f'{k} = "archive"\n' + config)
        with self.assertRaisesRegex(ValueError, "library settings"):
            check(config + "leanOptions.autoImplicit = true\n")
        with self.assertRaisesRegex(ValueError, "options"):
            check(config.replace("false", "true"))

    def test_direct_dependencies_and_declared_entries(self):
        files, clients = {"Foo.A": self.file, "Foo.B": self.file}, {"Main": self.file}
        info = {"foo": dict(entries=["Foo.A"], roots=["Foo"], dependencies=["mathlib"])}
        def check(dependency, entry):
            return ext.boundaries(files, {"Foo": "foo"}, clients,
                                  lambda _: {"Foo.A": {dependency}, "Foo.B": set(), "Main": {entry}},
                                  packages=info)
        check("Mathlib.Basic", "Foo.A")
        with self.assertRaisesRegex(ValueError, "Undeclared"):
            check("TauCeti.X", "Foo.A")
        with self.assertRaisesRegex(ValueError, "entry"):
            check("Foo.B", "Foo.B")

    def test_qin_support_covers_the_entire_union(self):
        lib = dict(name="DifferentialGeometry", roots=["D.Metric"], globs=["D.Metric", "D.Poisson"])
        targets = set(lib["globs"])
        ext.check_targets(lib, targets, ["D.Metric"])
        for args in (dict(roots=[]), dict(roots=["D.Poisson"]),
                     dict(globs=["D.Metric"]), dict(globs=["D.Metric", "D.*"]),
                     dict(globs=lib["globs"] + ["D.Poisson"]), dict(srcDir="archive")):
            with self.subTest(args=args), self.assertRaises(ValueError):
                ext.check_targets(lib | args, targets, ["D.Metric"])
        for bad in ([], ["D.Metric", "D.Metric"]):
            with self.assertRaises(ValueError):
                ext.check_targets(lib | dict(roots=bad), targets, bad)
        with self.assertRaises(ValueError):
            ext.check_targets(lib, targets)
        with self.assertRaises(ValueError):
            ext.check_targets(lib | dict(roots=["D.Missing"]), targets, ["D.Missing"])

    def test_qin_reexports_and_nonempty_providers(self):
        name = "DifferentialGeometry.Active"
        modules = [name, *sorted(ext.QIN_REEXPORTS)]
        header = f"Module {name} (2 declarations)"
        reexports = [f"Module {m} (0 declarations)" for m in modules[1:]]
        summary = f"Checked 2 declarations (1 private) in {len(modules)} modules. Axioms [propext]"
        lines = [header, "  foo", "  _private.bar", *reexports, summary]
        output = "\n".join(lines)
        ext.check_audited_modules(modules, output)
        for bad in (lines[:-1], lines[1:], lines + [summary], lines[:-2] + [summary],
                    [header, *reexports], [*reexports, *reexports],
                    [header, "  foo", "  foo", *reexports, summary]):
            with self.assertRaises(ValueError):
                ext.check_audited_modules(modules, "\n".join(bad))
        for before, after in (("1 private", "0 private"), ("2 declarations", "0 declarations"),
                              ("0 declarations", "1 declarations"), ("propext", "sorryAx")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                ext.check_audited_modules(modules, output.replace(before, after, 1))
        other = output.replace(reexports[0], reexports[0].replace("(0", "(1") + "\n  extra")
        with self.assertRaisesRegex(ValueError, "inventory"):
            ext.check_audited_modules(modules, other)

    def test_checked_ci_output_does_not_repeat_the_audit(self):
        with (patch.object(sys, "argv", ["check_external.py", "--built-audit"]),
              patch.object(ext.os, "chdir"), patch.object(ext, "validate", return_value=["Foo.A"]),
              patch.object(ext, "audit") as audit, patch.object(ext, "check_qin_instances") as instances,
              patch.object(ext, "QIN_REEXPORTS", set())):
            log = "Module Foo.A (1 declarations)\n  _private.f\nChecked 1 declarations (1 private) in 1 modules. Axioms []\n"
            with patch.object(sys, "stdin", io.StringIO(log)):
                ext.main()
            for bad in ("", log.replace("Foo.A", "Foo.B"), log.replace("[]", "[sorryAx]")):
                with patch.object(sys, "stdin", io.StringIO(bad)), self.assertRaises(ValueError):
                    ext.main()
            instances.assert_called_once_with()
            audit.assert_not_called()

    def test_qin_inherited_tactics(self):
        owner = "differential-geometry"
        info = {owner: dict(roots=["DifferentialGeometry"], dependencies=["mathlib"])}
        for mod, dep in ext.QIN_BATTERIES.items():
            def check(source, target):
                ext.boundaries({source: self.file}, {"DifferentialGeometry": owner}, {},
                               lambda _: {source: {target}}, packages=info)
            check(mod, dep)
            with self.assertRaisesRegex(ValueError, "Undeclared"):
                check(mod, dep + ".Extra")
            with self.assertRaisesRegex(ValueError, "Undeclared"):
                check(mod + ".Other", dep)
        pin = next(x for x in ext.read(ext.ROOT / "lake-manifest.json")["packages"]
                   if x["name"] == "batteries")
        for pins in ([], [pin, pin], [dict(pin, url="other")], [dict(pin, rev="a" * 40)],
                     [dict(pin, inherited=False)], [dict(pin, subDir="other")]):
            with self.subTest(pins=pins), self.assertRaisesRegex(ValueError, "Batteries"):
                ext.check_batteries({"packages": pins})

    def test_duplicate_or_missing_targets(self):
        info = dict(package="Foo", scope="selection", roots=["Foo"], maintained=["Foo.A", "Foo.A"], entries=["Foo.A"])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            ext.support(self.root, info, set(), {})
        info["maintained"].pop()
        with self.assertRaisesRegex(ValueError, "Missing maintained"):
            ext.support(self.root, info, set(), {})

    def test_forbidden_or_unregistered_import(self):
        files = {"Foo.A": self.file}
        clients = {"LeanGeometry.Test": self.file}
        graph = {"Foo.A": {"Init"}, "LeanGeometry.Test": {"Foo.A"}}
        ext.boundaries(files, {"Foo"}, clients, lambda _: graph)
        for mod, dep in (("Foo.A", "LeanGeometry.Test"), ("LeanGeometry.Test", "Foo.Other"),
                         ("Foo.A", "DifferentialGeometry")):
            with self.subTest(mod=mod, dep=dep), self.assertRaisesRegex(ValueError, "import"):
                ext.boundaries(files, {"Foo", "DifferentialGeometry"}, clients,
                               lambda _: graph | {mod: {dep}})

    def test_registered_packages_have_disjoint_roots(self):
        origins = {"Mathlib": None, "LeanGeometry": None}
        ext.register(origins, ["Foo"], "foo")
        self.assertEqual(origins["Foo"], "foo")
        for root in ("Mathlib", "LeanGeometry", "Foo"):
            with self.assertRaisesRegex(ValueError, "Duplicate provider"):
                ext.register(origins, [root], "another")

    def test_stale_maintainer_record(self):
        info = dict(revision="a" * 40, repo="https://example.org/bar")
        summary = f"{info['revision']} {info['repo']} " + " ".join(
            f"(foo/{name})" for name in ext.DOCS | {ext.MAP})
        ext.check_summary(summary, "foo", info)
        for key in (info["revision"], "UPSTREAM.md", ext.MAP):
            with self.assertRaisesRegex(ValueError, "Stale maintainer"):
                ext.check_summary(summary.replace(key, ""), "foo", info)

    def lock_fixture(self):
        for filename in ("docs/upstreams.json", "docs/elliptic-integration.md", "lakefile.toml",
                         "lake-manifest.json", "lean-toolchain", "scripts/check_dependency_lock.py",
                         "test/LeanGeometryTests/BrunnMinkowskiInterface.lean",
                         "test/LeanGeometryTests/GaussianPoincareInterface.lean"):
            (self.root / filename).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ext.ROOT / filename, self.root / filename)
        for topic in ("Analysis", "Bridges", "Compat"):
            directory = f"LeanGeometry/{topic}/PDE"
            shutil.copytree(ext.ROOT / directory, self.root / directory)
        self.assert_lock()

    def assert_lock(self, error=None):
        result = subprocess.run([sys.executable, "-B", "scripts/check_dependency_lock.py"],
                                cwd=self.root, capture_output=True, text=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)

    def test_lock_cannot_redirect_the_package_config(self):
        self.lock_fixture()
        lock = ext.read(self.root / "lake-manifest.json")
        package = next(item for item in lock["packages"] if item.get("dir", "").startswith("external/"))
        package["configFile"] = "missing.toml"
        (self.root / "lake-manifest.json").write_text(json.dumps(lock))
        self.assert_lock("inconsistent vendored source")

    def test_retired_remote_cannot_return_under_an_alias(self):
        self.lock_fixture()
        index = ext.read(self.root / "docs/upstreams.json")
        path = self.root / "lake-manifest.json"
        for package in ("elliptic_regularity", "FormalPapers", "OpenGALib", "DifferentialGeometry"):
            provider = next(p for p in index["adopted"] if p["package"] == package)
            lock = ext.read(ext.ROOT / "lake-manifest.json")
            lock["packages"].append({"name": "Duplicate", "type": "git", "inherited": True,
                                     "rev": provider["revision"], "url": provider["repo"] + ".git"})
            path.write_text(json.dumps(lock))
            with self.subTest(package=package):
                self.assert_lock("retired Git source")

    def test_elliptic_comparison_requires_current_proofs_and_both_clients(self):
        self.lock_fixture()
        path = self.root / "docs/upstreams.json"
        for field in ("providers", "tests"):
            index = ext.read(ext.ROOT / "docs/upstreams.json")
            provider = next(p for p in index["adopted"] if p["package"] == "elliptic_regularity")
            provider["integration"][field].pop()
            path.write_text(json.dumps(index))
            with self.subTest(field=field):
                self.assert_lock("Stale Elliptic")
        shutil.copyfile(ext.ROOT / "docs/upstreams.json", path)
        for old in ("Analysis/PDE/Coordinates", "Bridges/PDE/Gradient"):
            with self.subTest(old=old):
                target = self.root / f"LeanGeometry/{old}.lean"
                missing = target.rename(self.root / "missing.lean")
                self.assert_lock("Stale Elliptic")
                missing.rename(target)

    def test_unrelated_pde_module_is_not_an_elliptic_provider(self):
        self.lock_fixture()
        (self.root / "LeanGeometry/Analysis/PDE/Independent.lean").write_text("module\n")
        self.assert_lock()

    def test_elliptic_forward_is_not_the_implementation(self):
        self.lock_fixture()
        path = self.root / "docs/upstreams.json"
        index = ext.read(path)
        entry = next(p for p in index["adopted"] if p["package"] == "elliptic_regularity")
        endpoint = entry["endpoints"][0]
        endpoint["replacement"] = endpoint["replacement"].replace("/Analysis/", "/Compat/")
        path.write_text(json.dumps(index))
        self.assert_lock("Stale Elliptic")

    def test_package_scope_never_disappears(self):
        for name in ("Test.lean", "lakefile.toml", "lake-manifest.json", ext.MAP):
            path = f"external/geometry/{name}"
            with self.subTest(path=path):
                self.assertEqual(pr_certificate.required_scopes({path}), {"external/geometry"})
                self.assertEqual(ci_scope.projects(path), ci_scope.ALL)


if __name__ == "__main__":
    unittest.main()
