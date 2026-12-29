"""Reproduce the Tosatti text checks, physical declarations and dependency tables.

After the root build and tests run 'lake env python3 scripts/check_kawa.py'.
Kernel replay is separate. See scripts/kawa and the verification guide.
"""

import argparse
from collections import Counter, defaultdict
from pathlib import Path
import os
import re
import subprocess
import sys

if __package__:
    from . import acceptance, check_imports
else:
    import acceptance
    import check_imports

ROOT = Path(__file__).resolve().parents[1]
ENTRY = {
    "Lecture": "LeanGeometry.KahlerRicciFlow.NegativeClass",
    "Integration": "LeanGeometry.KahlerRicciFlow.PotentialAndVolume",
}
WITNESS = {
    "Lecture": "KAWA.negative_uniform_rescaled",
    "Integration": "KAWA.integral_metricTrace_exact",
}


def scopes(graph):
    """Read the source headers independently of the two compiled clients."""
    def subjects(entry):
        return {m for m in check_imports.closure(graph, entry) if m.startswith("LeanGeometry.")}

    lecture, integrated = (subjects(ENTRY[k]) for k in ("Lecture", "Integration"))
    if not lecture < integrated or not integrated <= graph.keys():
        raise ValueError("Incomplete or disconnected lecture imports")
    return {"Lecture": lecture, "Integration": integrated - lecture}


def axioms(raw):
    used = set(raw.replace(",", " ").split()) if raw else set()
    if not used <= acceptance.STANDARD_AXIOMS:
        raise ValueError(f"Unexpected axioms {sorted(used)}")
    return sorted(used)


def parse(kind, modules, text):
    """Match every physical row with its separate Lean axiom output, in order."""
    lines = re.findall(r"^MODULE (\S+) (\d+)$", text, re.M)
    sizes = {m: int(n) for m, n in lines}
    rows = re.findall(r"^AX (\S+) (\S+) \[([^\]]*)\]$", text, re.M)
    edges = re.findall(r"^EDGE (\S+) (\S+)$", text, re.M)
    for label, items in [("MODULE", lines), ("AX", rows), ("EDGE", edges)]:
        if len(items) != len(re.findall("^" + label + r"\b", text, re.M)):
            raise ValueError(f"Malformed {label} record in {kind}")
    if len(sizes) != len(lines) or set(sizes) != modules:
        raise ValueError(f"Duplicate or missing module in {kind}: {set(sizes) ^ modules}")
    counts = Counter(m for m, _, _ in rows)
    if (not rows or counts != Counter(sizes)
            or len({(m, n) for m, n, _ in rows}) != len(rows)):
        raise ValueError(f"Duplicate or missing declaration in {kind}")
    audit = {(m, n): axioms(a) for m, n, a in rows}
    printed = [(match[1], axioms(match[2])) for match in acceptance.AXIOM_RECORD.finditer(text)]
    if printed != [(n, a) for (_, n), a in audit.items()]:
        raise ValueError(f"Unmatched #print axioms in {kind}")
    names = {n for _, n in audit}
    if (not any(n == WITNESS[kind] for n, _ in edges) or len(set(edges)) != len(edges)
            or any(n not in names for n, _ in edges)):
        raise ValueError(f"Invalid dependency edges in {kind}")
    return audit, edges


def merge_reports(rows, links, audit, edges, shared):
    """A public integration import may already occur in the lecture closure."""
    previous = {key: used for key, used in rows.items() if key[0] in shared}
    repeated = {key: used for key, used in audit.items() if key[0] in shared}
    if previous != repeated:
        raise ValueError("Inconsistent declarations or axioms in shared modules")
    names = {name for _, name in repeated}
    if {e for e in links if e[0] in names} != {e for e in edges if e[0] in names}:
        raise ValueError("Inconsistent dependency edges in shared modules")
    rows.update(audit)
    links.extend(edge for edge in edges if edge[0] not in names)


def check_links(rows, links, parent):
    names = {n for _, n in rows}
    if any(dep not in names for _, dep in links):
        raise ValueError("Unresolved lecture dependency")
    private = [(name, dep) for name, dep in links
               if name not in parent and dep in parent and dep.startswith("_private.")]
    if not private:
        raise ValueError("Missing private dependencies from integration into the lectures")
    print("Private calls into the lectures", len(private), flush=True)


def lean(log, *args, source=None):
    command = ["lean", "-j1", "-DwarningAsError=true", *args]
    result = subprocess.run(command, cwd=ROOT, input=source, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env=dict(os.environ, LEAN_NUM_THREADS="1"))
    log.write_text(result.stdout)
    if result.returncode or re.search(r"(?im)\b(?:warning|error):", result.stdout):
        raise ValueError(f"Failed {log}\n{result.stdout[-1800:]}")
    return result.stdout


def duplicates(rows, directory):
    """Import each competing provider alone, as in the original check.py."""
    owners = defaultdict(list)
    for module, name in rows:
        owners[name].append(module)
    for name, modules in sorted(owners.items()):
        if len(modules) < 2:
            continue
        rendered = set()
        for module in modules:
            source = (f"import {module}\nimport Mathlib.Util.AssertNoSorry\n"
                      f"assert_no_sorry {name}\n#print axioms {name}\n#print {name}\n")
            text = lean(directory / f"{module}-{name}.log", "--stdin", source=source)
            records = [(m[1], axioms(m[2])) for m in acceptance.AXIOM_RECORD.finditer(text)]
            if records != [(name, rows[module, name])]:
                raise ValueError(f"Axiom mismatch for {module} / {name}")
            rendered.add(text)
        if len(rendered) != 1:
            raise ValueError(f"Conflicting generated declarations for {name}")
        print("Matched", name, *modules, flush=True)


def check(directory, audit_only):
    if not os.environ.get("LEAN_PATH"):
        raise ValueError("Run with lake env after building the root library and tests")
    directory.mkdir(parents=True, exist_ok=True)
    graph = check_imports.imports(check_imports.sources(ROOT / "LeanGeometry"))
    driver = check_imports.imports({"driver": ROOT / "test/LeanGeometryTests.lean"})["driver"]
    rows, links, parent = {}, [], set()
    groups = scopes(graph)
    for kind, expected in groups.items():
        shared = set()
        if kind == "Integration":
            # PotentialAndVolume reexports its direct library imports. The
            # Lean client audits those even when already visited via Lecture.
            shared = graph[ENTRY[kind]] & groups["Lecture"]
            expected = expected | shared
        text = lean(directory / f"{kind}.log", f"test/independent/Kahler{kind}.lean")
        audit, edges = parse(kind, expected, text)
        if kind == "Lecture":
            parent.update(n for _, n in audit)
        merge_reports(rows, links, audit, edges, shared)
        print(kind, len(expected), "modules,", len(audit), "declarations,", len(edges), "edges", flush=True)
    check_links(rows, links, parent)
    duplicates(rows, directory)
    with (directory / "axioms.tsv").open("w") as stream:
        print("module", "declaration", "visibility", "axioms", sep="\t", file=stream)
        for (module, name), used in sorted(rows.items()):
            visibility = "private" if name.startswith("_private.") else "public"
            print(module, name, visibility, ", ".join(used) or "[]", sep="\t", file=stream)
    with (directory / "edges.tsv").open("w") as stream:
        print("declaration", "uses", sep="\t", file=stream)
        for name, dep in sorted(links):
            print(name, dep, sep="\t", file=stream)
    if audit_only:
        print("Audit only. No registered text clients replayed.")
        return
    tests = ROOT / "test"
    for kind in ENTRY:
        folder = tests / "LeanGeometryTests/Kahler" / kind
        clients = {p for sub in ("Checks", "Review") for p in (folder / sub).rglob("*.lean")}
        clients.add(folder / "Public.lean")
        for path in sorted(clients):
            module = ".".join(path.relative_to(tests).with_suffix("").parts)
            if module not in driver:
                raise ValueError(f"Unregistered lecture client {module}")
            lean(directory / f"{module}.log", "--stdin", source=path.read_text())
            print("Passed", module, flush=True)
        print(kind, len(clients), "independent client runs", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/kawa-audit")
    parser.add_argument("--audit-only", action="store_true")
    args = parser.parse_args()
    try:
        check(args.output, args.audit_only)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
