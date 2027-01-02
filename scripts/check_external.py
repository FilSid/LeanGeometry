"""Verify vendored Git blobs, local changes, maintained imports and declaration audits."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

if __package__:
    from . import acceptance, check_imports
else:
    import acceptance
    import check_imports

ROOT = Path(__file__).resolve().parents[1]
MAP = "SOURCE_MAP.json"
DOCS = {"UPSTREAM.md", "MODIFICATIONS.md"}
MODULE = re.compile(r"[A-Za-z_][\w']*(?:\.[\w']+)*")


def read(file):
    return json.loads(file.read_bytes(), object_pairs_hook=acceptance.unique_fields)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def inventory(root):
    result = {}
    for directory, dirs, files in os.walk(root, onerror=lambda error: sys.exit(str(error))):
        if Path(directory) == root and ".lake" in dirs:
            dirs.remove(".lake")
        for name in dirs + files:
            path = Path(directory) / name
            require(not path.is_symlink(), f"Unexpected symlink {path}")
        for name in files:
            path = Path(directory) / name
            key = path.relative_to(root).as_posix()
            if key == MAP or key in DOCS:
                continue
            require(path.is_file(), f"Expected regular file {path}")
            # Git object IDs make the original directly addressable via git cat-file.
            content = path.read_bytes()
            result[key] = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
    return result


def upstream(repo, revision):
    tree = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "ls-tree",
                                    "-rz", "--full-tree", revision])
    require(tree.endswith(b"\0"), "Missing upstream tree or truncated Git output")
    sources = {}
    for row in tree[:-1].split(b"\0"):
        header, path = row.split(b"\t", 1)
        mode, kind, oid = header.split()
        require(mode in (b"100644", b"100755") and kind == b"blob", f"Check {path!r} manually")
        sources[path.decode()] = oid.decode()
    return sources


def mapped(info, local, tree):
    """Map original paths to Git objects. Retain explicit deletions for full snapshots."""
    moves = info.get("from", {})
    added = set(info["local"])
    require(added <= local.keys() and moves.keys() <= local.keys(), "Stale local or moved path")
    require(not added.intersection(moves), "Ambiguous source mapping")
    rows, used = {}, set()
    for key, oid in sorted(local.items()):
        src = moves.get(key, key)
        if key in added:
            rows[key] = [None, oid]
        else:
            require(src in tree and src not in used, f"Missing or duplicated origin {src}")
            used.add(src)
            rows[key] = [tree[src], oid]
    deleted = info.get("removed", {})
    require(all(deleted.values()) and tree.keys() >= deleted.keys(), "Explain each removed path")
    if info["scope"] == "snapshot":
        require(tree.keys() - used == deleted.keys(), "Snapshot omissions differ from recorded removals")
    else:
        require(info["scope"] == "selection" and not deleted, "Unexpected source policy")
    return {"revision": info["revision"], "files": rows, "removed": {k: tree[k] for k in deleted}}


def verify_map(root, info, repo=None, write=False):
    rev = info["revision"]
    require(re.fullmatch("[a-f0-9]{40}", rev), f"Expected immutable Git pin for {root}")
    local = inventory(root)
    if repo:
        expected = mapped(info, local, upstream(repo, rev))
        if write:
            # One path per line keeps large source reviews diffable.
            header = json.dumps({k: v for k, v in expected.items() if k != "files"}, sort_keys=True)
            rows = [json.dumps(k, ensure_ascii=False) + ": " + json.dumps(row)
                    for k, row in expected["files"].items()]
            (root / MAP).write_text(header[:-1] + ', "files": {\n' + ",\n".join(rows) + "\n}}\n")
        require(expected == read(root / MAP), f"Upstream mapping mismatch for {root}")
    data = read(root / MAP)
    require(data["revision"] == rev and data["files"].keys() == local.keys(),
            f"Missing, extra or unrecorded file in {root}")
    require(data["removed"].keys() == info.get("removed", {}).keys(), f"Unrecorded removals in {root}")
    additions = {k for k, pair in data["files"].items() if pair[0] is None}
    require(additions == set(info["local"]), f"Stale local additions for {root}")
    for key, (old, new) in data["files"].items():
        require(old is None or re.fullmatch("[a-f0-9]{40}", old), f"Invalid source ID for {key}")
        require(new == local[key], f"Unrecorded modification of {root / key}")
        if old and old != new and key.endswith(".lean"):
            with (root / key).open(encoding="utf-8") as f:
                require("Modified by LeanGeometry" in f.read(2048), f"Missing change notice in {key}")
    return set(local)


def check_targets(lib, targets, replacements=None):
    keys = {"name", "roots"}
    if replacements is not None:
        # The original adapter roots are permanent retirement obligations.
        # Every application, reexport and dependency is an explicit target.
        keys.add("globs")
        require(replacements and len(set(replacements)) == len(replacements)
                and set(replacements) <= targets and sorted(lib.get("roots", [])) == sorted(replacements),
                "Qin replacement roots differ from the retirement inventory")
    require(lib.keys() == keys, f"Unexpected library settings in {lib['name']}")
    selected = lib["roots" if replacements is None else "globs"]
    require(sorted(selected) == sorted(targets), f"Unexpected library expansion in {lib['name']}")


def support(root, info, paths, pins):
    name = info["package"]
    require(info["scope"] in {"selection", "snapshot"}, f"Unknown scope in {name}")
    modules = info["maintained"]
    roots = set(info["roots"])
    require(modules and len(set(modules)) == len(modules), f"Empty or duplicate module in {name}")
    require(set(info["entries"]) <= set(modules) and info["entries"], f"Stale entries in {name}")
    files = {}
    for mod in modules:
        require(MODULE.fullmatch(mod) and mod.partition(".")[0] in roots,
                f"Unexpected module {mod} in {name}")
        key = mod.replace(".", "/") + ".lean"
        require(key in paths, f"Missing maintained module {mod}")
        files[mod] = root / key
    sources = {f for f in paths if f.endswith(".lean")}
    if info["scope"] == "selection":
        require(sources == {str(f.relative_to(root)) for f in files.values()},
                f"Unmaintained selected module in {name}")
    require("lakefile.lean" not in paths, f"Unexpected Lake overrides for {name}")
    config = tomllib.loads((root / "lakefile.toml").read_text())
    require(config["name"] == name and config["require"] == [pins[n] for n in info["dependencies"]],
            f"Different dependencies in {name}")
    # Bind the source and output directories, module expansion and effective
    # compiler settings. A library override can negate a package setting.
    allowed = {"name", "version", "keywords", "defaultTargets", "platformIndependent",
               "leanOptions", "require", "lean_lib"}
    require(config.keys() <= allowed and set(config["defaultTargets"]) == roots,
            f"Unexpected package settings for {name}")
    require(config.get("leanOptions") == info["options"], f"Unexpected options for {name}")
    require({lib["name"] for lib in config["lean_lib"]} == roots,
            f"Wrong Lean library roots in {name}")
    for lib in config["lean_lib"]:
        targets = {m for m in modules if m.partition(".")[0] == lib["name"]}
        replacements = None
        if name == "DifferentialGeometry":
            replacements = read(ROOT / "docs/package-retirements.json")["compat/qin"]["modules"]
        check_targets(lib, targets, replacements)
    return files


# Two public reexports in the pinned Qin sources use Mathlib's inherited
# Batteries package directly. Do not admit the rest of the namespace.
QIN_BATTERIES = {
    "DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth": "Batteries.Tactic.Alias",
    "DifferentialGeometry.External.DeGiorgi.Common": "Batteries.Tactic.OpenPrivate",
}


def check_batteries(lock):
    pins = [pkg for pkg in lock["packages"] if pkg["name"] == "batteries"]
    require(len(pins) == 1 and pins[0].get("inherited") is True and pins[0].get("type") == "git"
            and pins[0].get("url") == "https://github.com/leanprover-community/batteries"
            and pins[0].get("subDir") is None
            and pins[0].get("rev") == "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
            "Qin public tactic imports require the reviewed Batteries pin")


def boundaries(files, providers, clients, parse=check_imports.imports, *, packages=None):
    graph = parse(files | clients)
    for mod, imports in graph.items():
        for dep in imports:
            prefix = dep.partition(".")[0]
            if mod in files:
                require(prefix not in {"LeanGeometry", "LeanGeometryTests", "Papers"},
                        f"Reverse import {mod} -> {dep}")
                if packages is not None:
                    owner = providers[mod.partition(".")[0]]
                    spec = packages[owner]
                    allowed = {"Init", "Lean", "Std", *spec["roots"]}
                    allowed.update("Mathlib" if name == "mathlib" else name for name in spec["dependencies"])
                    if (owner == "differential-geometry" and "mathlib" in spec["dependencies"]
                            and QIN_BATTERIES.get(mod) == dep):
                        check_batteries(read(ROOT / "lake-manifest.json"))
                    else:
                        require(prefix in allowed, f"Undeclared dependency {mod} -> {dep}")
            if prefix in providers:
                if packages is not None and mod in clients:
                    require(dep in packages[providers[prefix]]["entries"],
                            f"Unrecorded direct entry {mod} -> {dep}")
                require(dep in files and dep != "DifferentialGeometry",
                        f"Unsupported import {mod} -> {dep}. Update the maintained inventory.")
    return graph


def check_summary(summary, slug, info):
    require(info["revision"] in summary and info["repo"] in summary and
            all(f"({slug}/{f})" in summary for f in DOCS | {MAP}), f"Stale maintainer index for {slug}")


def register(providers, roots, slug):
    require(set(providers).isdisjoint(roots) and len(roots) == len(set(roots)),
            f"Duplicate provider in {slug}")
    providers.update(dict.fromkeys(roots, slug))


def check_paperlib(info, graph, clients):
    """Keep all direct clients, library reachability and the default entry distinct."""
    def selected(modules):
        return {dep for mod in modules for dep in graph.get(mod, ()) if dep.startswith("PaperLib.")}

    def closure(modules):
        found = set()
        todo = list(modules)
        while todo:
            mod = todo.pop()
            if mod not in found:
                found.add(mod)
                todo.extend(graph.get(mod, ()))
        return {mod for mod in found if mod.startswith("PaperLib.")}

    library = {mod for mod in clients if mod.startswith("LeanGeometry.")}
    require(not closure(["LeanGeometry"]), "PaperLib must stay opt-in")
    require(selected(clients) == set(info["entries"]), "Stale direct PaperLib entries")
    require(closure(library) == set(info["library"]), "Stale PaperLib library coverage")
    require(closure(clients) == set(info["maintained"]), "Stale PaperLib test coverage")


def validate(index, args):
    external = ROOT / "external"
    packages = index["vendored"]
    require({p.name for p in external.iterdir() if p.name != "README.md"} == packages.keys(),
            "Unregistered or missing external project")
    pins = {item["name"]: item for item in tomllib.loads((ROOT / "lakefile.toml").read_text())["require"]}
    paths = {k: v["path"] for k, v in pins.items() if v.get("path", "").startswith("external/")}
    for name, path in paths.items():
        require(pins[name] == {"name": name, "path": path}, f"Unexpected root overrides for {name}")
    expected = {}
    files, providers = {}, dict.fromkeys(("Lean", "Init", "Mathlib", "TauCeti", "LeanGeometry",
                                         "LeanGeometryTests"), None)
    summary = (external / "README.md").read_text()
    users = (ROOT / "README.md").read_text().split("## Upstream libraries\n")[1].split("\n## ")[0]
    for slug, info in packages.items():
        directory = external / slug
        require(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug) and not directory.is_symlink(),
                f"Invalid external directory {slug}")
        repo = args.origin[1] if args.origin and args.origin[0] == slug else None
        require(info["scope"] in {"selection", "snapshot"}, f"Unknown source scope for {slug}")
        inventory_paths = verify_map(directory, info, repo, args.write)
        require({"LICENSE", "README.md", *info["notices"]} <= inventory_paths,
                f"Missing attribution for {slug}")
        for filename in DOCS:
            doc = (directory / filename).read_text()
            require(info["revision"] in doc and info["repo"] in doc, f"Stale {slug}/{filename}")
        check_summary(summary, slug, info)
        require(info["repo"] in users and info["original_toolchain"] and info["checks"] and
                info["exit"] and info["license"], f"Missing source information for {slug}")
        if info["status"] == "candidate":
            continue
        require(info["status"] == "adopted", f"Invalid status for {slug}")
        require(info["package"] not in expected, f"Duplicate package in {slug}")
        expected[info["package"]] = f"external/{slug}"
        register(providers, info["roots"], slug)
        files.update(support(directory, info, inventory_paths, pins))
    require(paths == expected, "Vendored packages disagree with root Lake requirements")
    if files and not args.files_only:
        clients = check_imports.sources(ROOT / "LeanGeometry") | check_imports.sources(ROOT / "test/LeanGeometryTests")
        for pattern in ("test/independent/*.lean", "test/external/**/*.lean", "scripts/*.lean",
                        "examples/starter/*.lean"):
            clients.update({str(p): p for p in ROOT.glob(pattern)})
        owners = {n: slug for n, slug in providers.items() if slug}
        graph = boundaries(files, owners, clients, packages=packages)
        for mod, dep in QIN_BATTERIES.items():
            require(dep in graph.get(mod, set()), f"Missing Qin import {mod} -> {dep}")
        check_paperlib(packages["paperlib"], graph, clients)
        for info in packages.values():
            if info["status"] != "adopted":
                continue
            reachable = set()
            todo = list(info["entries"])
            while todo:
                module = todo.pop()
                if module not in reachable:
                    reachable.add(module)
                    todo.extend(graph[module] & files.keys())
            require(set(info["maintained"]) <= reachable,
                    f"Maintained module unreachable from entries in {info['package']}")
    return sorted(files)


QIN_ENTRY = "DifferentialGeometry.Topology.Simplex.Coordinates"
QIN_LAPLACIAN = "DifferentialGeometry.Geometry.Operator.Laplacian.Basic"
INSTANCE_OUTPUT = [
    "StdSimplex.contractibleSpace (Fin 3)",
    "StdSimplex.locallyPathConnectedSpace Empty",
    "instContMDiffCovariantDerivativeRealTrivialTrivial",
    "instSMulContMDiffMap",
    "instModuleContMDiffMap",
    "instIsScalarTowerContMDiffMap",
    "instSMulCommClassContMDiffMap",
]


def joint_imports(source):
    """Exercise both modes because legacy imports also load hidden dependencies."""
    header, imports, body = source.split("\n\n", 2)
    qin = [f"import {QIN_ENTRY}", f"import {QIN_LAPLACIAN}"]
    lines = imports.splitlines()
    other = lines[len(qin):]
    require(header == "module" and lines[:len(qin)] == qin and
            any(line.startswith("import TauCeti.") for line in other),
            "Expected Qin and Tau Ceti provider imports")
    for mode in ("module", ""):
        for group in (qin + other, other + qin):
            yield "\n".join([mode, *group, "", body])


def check_qin_instances():
    subprocess.run(["lake", "build", "--wfail", "+LeanGeometry.Imports.Bundles",
                    "+TauCeti.Geometry.Manifold.VectorBundle.Section.Module"], check=True)
    source = (ROOT / "test/external/QinProviders.lean").read_text()
    for client in joint_imports(source):
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                text=True, input=client, stdout=subprocess.PIPE)
        require(result.returncode == 0 and result.stdout.splitlines() == INSTANCE_OUTPUT,
                f"Unexpected Qin or Tau Ceti instance selection: {result.stdout}")


QIN_REEXPORTS = {
    "DifferentialGeometry.External.DeGiorgi." + name
    for name in ("Common", "Foundations", "SobolevSpace", "UnitBallApproximationCore",
                 "UnitBallApproximation")
}


def audit_inventory(modules, output, *, expected_empty=frozenset()):
    """Check exact module, declaration and axiom evidence from LibraryAxioms --external."""
    lines = iter(output.splitlines())
    expected = set(modules)
    require(len(expected) == len(modules), "Duplicate audit target")
    empty = set()
    total = private = 0
    for _ in modules:
        match = re.fullmatch(r"Module (\S+) \((\d+) declarations\)", next(lines, ""))
        require(match and match[1] in expected, "Incomplete external audit")
        module, count = match[1], int(match[2])
        expected.remove(module)
        if module.startswith("DifferentialGeometry.") and count == 0:
            empty.add(module)
        names = set()
        for _ in range(count):
            row = next(lines, "")
            name = row[2:]
            require(row.startswith("  ") and name.strip() and name not in names,
                    f"Missing or repeated declaration in {module}")
            names.add(name)
            private += name.startswith("_private.")
        total += count
    require(empty == expected_empty, f"Unexpected declaration inventory for modules {sorted(empty ^ expected_empty)}")
    summary = re.fullmatch(rf"Checked {total} declarations \({private} private\) in {len(modules)} "
                           r"modules\. Axioms \[(.*)\]", next(lines, ""))
    require(summary and total and next(lines, None) is None, "Incomplete external audit summary")
    used = set(summary[1].split(", ")) if summary[1] else set()
    require(used <= acceptance.STANDARD_AXIOMS, "Unexpected external axiom")


def check_audited_modules(modules, output):
    audit_inventory(modules, output, expected_empty=QIN_REEXPORTS)


def audit(modules):
    subprocess.run(["lake", "build", "--wfail", *("+" + m for m in modules)], check=True)
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             "test/independent/LibraryAxioms.lean", "--external", *modules],
                            stdout=subprocess.PIPE, text=True)
    sys.stdout.write(result.stdout)
    result.check_returncode()
    check_audited_modules(modules, result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--files-only", action="store_true", help="offline, without Lean")
    group.add_argument("--build", action="store_true", help="strict targets and transitive axiom audit")
    group.add_argument("--built-audit", action="store_true",
                       help="CI only: check the deployed auditor's output on stdin after the strict build")
    parser.add_argument("--origin", nargs=2, metavar=("SLUG", "LOCAL_GIT_REPOSITORY"))
    parser.add_argument("--write", action="store_true", help="refresh the selected map from --origin")
    args = parser.parse_args()
    os.chdir(ROOT)
    index = read(ROOT / "docs/upstreams.json")
    if args.write and not args.origin or args.origin and args.origin[0] not in index["vendored"]:
        parser.error("Supply --origin with a registered slug and a local Git repository")
    modules = validate(index, args)
    if args.build or args.built_audit:
        require(modules, "No maintained external modules to audit")
        if args.build:
            audit(modules)
        else:
            check_audited_modules(modules, sys.stdin.read())
        check_qin_instances()
    print(f"Checked {len(index['vendored'])} source maps and {len(modules)} maintained module records.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, IndexError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"External source check failed: {error}")
