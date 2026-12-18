#!/usr/bin/env python3
"""Check module paths, package boundaries and test coverage with Lean's import parser.

Run from the repository root. Pass module names to show their transitive
local dependencies and the clients affected by an edit, without a build.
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


def imports(files: dict[str, Path]) -> dict[str, set[str]]:
    # Use Lean's parser for public, private, meta and import-all edges.
    paths = json.dumps([str(path) for path in files.values()], ensure_ascii=False)
    code = f"""import Lean.Elab.ParseImportsFast
open Lean
#eval show IO Unit from do
  for file in ({paths} : List String) do
    let hdr ← parseImports' (← IO.FS.readFile file) file
    IO.println (toJson (hdr.imports.map (·.module))).compress
"""
    lines = subprocess.check_output(["lean", "--stdin"], input=code, text=True).splitlines()
    return {name: set(json.loads(line)) for name, line in zip(files, lines, strict=True)}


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
            todo.extend(graph[node])
    return seen


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("modules", nargs="*", help="fully qualified library or test module")
    args = cli.parse_args()
    library = sources(Path(LIB))
    tests = sources(Path("test") / TEST)
    files = library | tests
    graph = imports(files)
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

    print(f"Checked {len(library)} library modules and {len(tests)} test modules.")
    reverse = {name: set() for name in graph}
    for name, deps in graph.items():
        for dep in deps:
            reverse[dep].add(name)
    for name in args.modules:
        if name not in graph:
            cli.error(f"unknown module {name}")
        related = closure(reverse, name) - {name}
        clients = sorted(related.intersection(tests))
        print(f"{name}  local modules={len(closure(graph, name) & library.keys())}  "
              f"downstream modules={len(related) - len(clients)}  tests={len(clients)}")
        for client in clients:
            print(f"  {client}")


if __name__ == "__main__":
    main()
