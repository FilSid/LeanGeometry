#!/usr/bin/env python3
"""Check module paths, package boundaries and test coverage with Lean's import parser.

Run from the repository root. Pass module names to find candidate clients
via static imports, including independent examples and the topic index.
This does not build or run the clients.
"""
from __future__ import annotations

import argparse
from graphlib import CycleError, TopologicalSorter
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

if __package__:
    from . import check_knowledge_map
else:
    import check_knowledge_map

LIB = "LeanGeometry"
TEST = "LeanGeometryTests"


def sources(root: Path) -> dict[str, Path]:
    files = {}
    for path in [root.with_suffix(".lean"), *sorted(root.rglob("*.lean"))]:
        parts = path.relative_to(root.parent).with_suffix("").parts
        for part in parts:
            if not part[0].isupper() or not part.isalnum():
                raise SystemExit(
                    f"{path}: expected an UpperCamelCase module component, got {part!r}. "
                    "See docs/architecture.md#naming."
                )
        # Only the author can decide whether a suffix has mathematical meaning.
        if re.search(r"(?:Aux|Part[0-9]+|Step[0-9]+|New|Final)$", parts[-1]):
            print(f"{path}: review the suffix. Prefer the mathematical topic to a proof stage.",
                  file=sys.stderr)
        files[".".join(parts)] = path
    return files


def imports(files: dict[str, Path], *, roots: set[str] | None = None) -> dict[str, set[str]]:
    """Parse once. Only named checks may defer header errors outside their import closure."""
    # Lean reports header errors per file even when the batch exits successfully.
    if any("\n" in str(p) or "\r" in str(p) for p in files.values()):
        raise SystemExit("Lean batch paths must fit on one line")
    paths = "".join(f"{path}\n" for path in files.values())
    raw = subprocess.check_output(["lean", "--deps-json", "--stdin"], input=paths, encoding="utf-8")
    graph, errors = {}, {}
    for (name, path), row in zip(files.items(), json.loads(raw)["imports"], strict=True):
        if row["errors"]:
            errors[name] = f"{path}: {' '.join(row['errors'])}"
            graph[name] = set()
        else:
            graph[name] = {imp["module"] for imp in row["result"]["imports"]}
    if errors:
        required = graph.keys() if roots is None else closure({**graph, "": roots}, "")
        for name, error in errors.items():
            if name in required or name == TEST:
                raise SystemExit(error)
    return graph


def independent_roots() -> set[str]:
    roots = {TEST, "Papers"}
    for path in Path("papers").rglob("lakefile.toml"):
        if ".lake" in path.parts:
            continue
        for lib in tomllib.loads(path.read_text(encoding="utf-8")).get("lean_lib", []):
            roots.update(lib.get("roots", [lib["name"]]))
    return roots


def closure(graph: dict[str, set[str]], start: str) -> set[str]:
    todo = [start]
    seen = set()
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(graph.get(node, ()))  # External packages are leaves.
    return seen


def check_elliptic_providers(graph: dict[str, set[str]], record: dict) -> None:
    """Match the two replacement proofs to their actual library imports."""
    actual = {dep for end in record["endpoints"] for dep in closure(graph, end["module"])
              if dep.startswith(f"{LIB}.")}
    expected = set(record["integration"]["providers"])
    if actual != expected:
        raise SystemExit(f"Elliptic proof imports changed. Missing {sorted(expected - actual)}, "
                         f"unrecorded {sorted(actual - expected)}. Review docs/upstreams.json.")


def check_topic_boundaries(graph: dict[str, set[str]]) -> None:
    """Guard the extracted subjects, including indirect and proof-only imports."""
    legacy = f"{LIB}.Compat."
    for module, dependencies in graph.items():
        if module == LIB or module.startswith(f"{LIB}."):
            for dep in dependencies:
                if dep.startswith(legacy):
                    raise SystemExit(
                        f"{module} uses legacy import {dep}. Import the implementation directly. "
                        "See docs/architecture.md#mathematical-comparisons."
                    )
    for topic in (
        "Analysis.Calculus.SecondDerivative", "Geometry.Submanifold.MeanCurvature",
        "Geometry.Submanifold.Variation", "GMT.MeanCurvatureFlow.ChartCurvature",
        "MeanCurvatureFlow", "MeanCurvatureFlow.Brakke",
        "GMT.Rectifiable.SurfacePatches", "GMT.Varifold.SurfaceVariation",
        "GMT.Varifold.IntegralSurface",
    ):
        entry = f"{LIB}.{topic}"
        for dep in sorted(closure(graph, entry)):
            if dep == "LeanGeometry.Ilmanen1995" or dep.startswith("LeanGeometry.Ilmanen1995."):
                raise SystemExit(f"{entry} depends on paper module {dep}")
    for dep in sorted(closure(graph, LIB)):
        if dep == "PaperLib" or dep.startswith("PaperLib."):
            raise SystemExit(f"Keep PaperLib opt-in: {LIB} reaches {dep}")


def reverse_imports(graph: dict[str, set[str]]) -> dict[str, set[str]]:
    reverse = {name: set() for name in graph}
    for name, deps in graph.items():
        for dep in deps:
            reverse[dep].add(name)
    return reverse


def show_clients(graph: dict[str, set[str]], library: set[str], tests: set[str],
                 extra: set[str], modules: list[str]) -> None:
    """Show the union of reachable clients while keeping their imports separate."""
    reverse = reverse_imports(graph)
    # Leave the aggregate out of both the counts and the focused Lake targets.
    tests = tests - {TEST}
    affected = set()
    for name in dict.fromkeys(modules):
        related = closure(reverse, name)
        affected.update(related)
        print(f"{name}  local modules={len(closure(graph, name) & library)}  "
              f"downstream modules={len((related & library) - {name})}  "
              f"test targets={len(related & tests)}")

    targets = affected & tests
    direct = {t for t in targets if graph[t].intersection(modules) or t in modules}
    clients = affected & extra
    print("Static candidates only. No clients run. Dynamic audits and other packages may apply.")
    for label, names in (("Direct tests", direct), ("Other reachable tests", targets - direct)):
        if names:
            print(label + ":", *("+" + t for t in sorted(names)))
    for path in sorted(clients):
        print("Independent client:", path)
    indexed = affected & check_knowledge_map.indexed_imports().keys()
    if indexed:
        print("Indexed imports:", *sorted(indexed))
    if not (targets or clients or indexed):
        print("No static client found in the queried scope.")


def checked_graph(library, tests, include_clients=False):
    """Validate the same static boundaries for discovery and batch verification."""
    files = library | tests
    extra = {}
    if include_clients:
        paths = sorted(Path("test/independent").rglob("*.lean"))
        paths.append(Path("examples/starter/GeometryStarter.lean"))
        extra = {str(path): path for path in paths}
    graph = imports(files | extra)
    check_topic_boundaries(graph)
    excluded = independent_roots()
    for name, deps in graph.items():
        for dep in sorted(deps):
            if name in library and any(dep == r or dep.startswith(r + ".") for r in excluded):
                raise SystemExit(f"{name} imports an independent project or test: {dep}")
            if dep.split(".")[0] in (LIB, TEST) and dep not in files:
                raise SystemExit(f"Missing local import {dep} in {name}")
            if name in library and dep == LIB:
                raise SystemExit(f"{name} imports the library root. Use a topic or leaf module.")
        graph[name] = deps.intersection(files)
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as exc:
        raise SystemExit("Import cycle: " + " -> ".join(exc.args[1])) from exc
    missing = tests.keys() - closure(graph, TEST)
    if missing:
        raise SystemExit("Unregistered test modules: " + ", ".join(sorted(missing)))

    index = json.loads(Path("docs/upstreams.json").read_text(encoding="utf-8"))
    records = [p for p in index["adopted"] if p["package"] == "elliptic_regularity"]
    if len(records) != 1:
        raise SystemExit("Expected one Elliptic comparison in docs/upstreams.json")
    check_elliptic_providers(graph, records[0])
    return graph, extra


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("modules", nargs="*", help="fully qualified library or test module")
    args = cli.parse_args()
    library = sources(Path(LIB))
    tests = sources(Path("test") / TEST)
    for name in args.modules:
        if name not in library and name not in tests:
            cli.error(f"unknown module {name}")
    graph, extra = checked_graph(library, tests, bool(args.modules))

    print(f"Checked {len(library)} library modules and {len(tests)} test modules.")
    if args.modules:
        show_clients(graph, set(library), set(tests), set(extra), args.modules)


if __name__ == "__main__":
    main()
