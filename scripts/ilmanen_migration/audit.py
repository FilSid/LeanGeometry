"""Reproduce the R50 → R51 → R52 declaration ledger. See docs/ilmanen-migration.md."""

import argparse
import csv
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
R50_BASE = "1d5b090a1a077300c95c2a60db07815d7dd20863"
R50_TREE = "cf9457abaefe8c218223a21763122ad5551f5ecf"
R51 = "e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd"
R52 = "f033c9db3ead20591d95fa4820be4c47d3771b08"
SCOPE = "LeanGeometry/Ilmanen1995"
LEGACY = {"SharpMaterialRadialAbsorption", "ProperLocalCurvatureEstimate"}
CHILDREN = {"app": 1, "lam": 3, "forall": 3, "let": 3, "proj": 3}


def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], text=True, **kwargs).strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def checkout():
    head = git("rev-parse", "HEAD")
    require(head in (R50_BASE, R51, R52), "wrong checkout")
    # R50 exists as a restored tree. Do not stage anything in the user's index.
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
        git("read-tree", "HEAD", env=env)
        git("add", "-u", "--", ".", env=env)
        if head == R50_BASE:
            git("add", "--", SCOPE, "test/LeanGeometryTests/IlmanenFlow.lean", env=env)
        tree = git("write-tree", env=env)
    expected = R50_TREE if head == R50_BASE else git("rev-parse", "HEAD^{tree}")
    require(tree == expected, f"unexpected source tree {tree}, expected {expected}")
    base = R50_BASE if head == R50_BASE else R51 + "^"
    delta = git("diff", "--name-only", base, R50_TREE if head == R50_BASE else R51, "--", SCOPE)
    modules = {Path(path).stem for path in delta.splitlines()} | LEGACY
    return {R50_BASE: 50, R51: 51, R52: 52}[head], modules


@dataclass
class Declaration:
    module: str
    line: int | None
    private: bool
    kind: str
    levels: list
    type: int
    body: int | None
    constructors: list

    def site(self):
        short = self.module.removeprefix("LeanGeometry.Ilmanen1995.")
        return f"{short}:{self.line or '-'}"


class Dump:
    def __init__(self, path):
        self.nodes = []
        self.decls = {}
        with path.open() as src:
            for line in src:
                row = json.loads(line)
                if row[0] == "decl":
                    # The same generated equation can be emitted by several modules.
                    old = self.decls.get(row[1])
                    if old:
                        require(old.line is None and list(vars(old).values())[1:] == row[3:],
                                f"ambiguous declaration {row[1]}")
                    else:
                        self.decls[row[1]] = Declaration(*row[2:])
                else:
                    self.nodes.append(row)

    def closure(self, sources):
        names, todo, seen = set(), list(sources), set()
        while todo:
            name = todo.pop()
            if name in names:
                continue
            names.add(name)
            d = self.decls[name]
            todo.extend(d.constructors)
            stack = [d.type, d.body]
            while stack:
                i = stack.pop()
                if i is None or i in seen:
                    continue
                seen.add(i)
                row = self.nodes[i]
                if row[0] in ("const", "proj") and row[1] in self.decls:
                    todo.append(row[1])
                if row[0] in CHILDREN:
                    stack.extend(row[CHILDREN[row[0]]:])
        return names

    @cache
    def digest(self, i):
        if i is None:
            return "-"
        row = self.nodes[i]
        n = CHILDREN.get(row[0], len(row))
        return sha(row[:n] + [self.digest(j) for j in row[n:]])

    def fingerprint(self, name):
        d = self.decls[name]
        return sha([d.private, d.kind, d.levels, d.constructors, self.digest(d.type),
                    self.digest(d.body)])


def sha(row):
    return hashlib.sha256(json.dumps(row, separators=(",", ":")).encode()).hexdigest()


@cache
def source(module):
    return Path(module.replace(".", "/") + ".lean").read_text().splitlines()


def check(file, code, **env):
    file.write_text(code)
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", file],
                   env=dict(os.environ, **env), stdout=file.with_suffix(".log").open("w"),
                   check=True)


def extract(out):
    rev, modules = checkout()
    out.mkdir(parents=True, exist_ok=True)
    dump = out / f"{rev}.jsonl"
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", HERE / "Export.lean"],
                   env=dict(os.environ, ILMANEN_DUMP=str(dump)), check=True)
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    HERE / "Notation.lean"], check=True)
    data = Dump(dump)
    sources = sorted(n for n, d in data.decls.items() if d.line and
                     d.module.startswith("LeanGeometry.Ilmanen1995.") and
                     d.module.split(".")[-1] in modules and
                     not source(d.module)[d.line - 1].lstrip().startswith("local notation"))
    public = [n for n in sources if not data.decls[n].private]
    # Probe the ordinary module environment, independent of the private export above.
    names = out / f"names{rev}.txt"
    names.write_text("\n".join(public))
    probe = """meta import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let some src ← IO.getEnv "NAMES" | throwError "missing input"
  let some dst ← IO.getEnv "VISIBLE" | throwError "missing output"
  let ns := (← IO.FS.readFile src).splitOn "\\n"
  IO.FS.writeFile dst (String.intercalate "\\n" (ns.filter fun n => env.contains n.toName))
"""
    visible = {}
    for mod in ["LeanGeometry", "LeanGeometry.Ilmanen1995.ProperLocalCurvatureEstimate",
                "LeanGeometry.Ilmanen1995.SharpMaterialRadialAbsorption"]:
        tag = mod.split(".")[-1]
        result = out / f"{tag}{rev}.txt"
        check(out / f"{tag}{rev}.lean", f"module\nimport {mod}\n" + probe,
              NAMES=str(names), VISIBLE=str(result))
        visible[tag] = result.read_text().splitlines()
    for label, imports, client in [
        ("root", ["LeanGeometry"], visible["LeanGeometry"]),
        ("direct", sorted({data.decls[n].module for n in public}), public)
    ]:
        check(out / f"{label}{rev}.lean", "module\n" +
              "".join(f"import {m}\n" for m in imports) +
              "".join(f"#check @{n}\n" for n in client))
    print(rev, len(modules), len(sources), len(public), len(visible["LeanGeometry"]))
    (out / f"{rev}.json").write_text(json.dumps(dict(sources=sources, **visible)))



RENAMES = {
    ("Inter.inter", "Min.min"): "inter",
    ("Set.instInter", "Set.instMin"): "inter",
    ("Union.union", "Max.max"): "union",
    ("Set.instUnion", "Set.instMax"): "union",
    ("ENorm.enorm", "ENorm.eNorm"): "eNorm",
}


def set_max_instance(old, new, i, j):
    """Match only the complete Set instance chain checked in Notation.lean."""
    if new.nodes[j][0] != "app":
        return False
    head, arg = new.nodes[j][1:]
    tag, name, *levels = new.nodes[head]
    if (tag, name) != ("const", "Set.instMax"):
        return False
    element = new.nodes[arg]
    if element[0] != "bvar":
        return False
    for proj in ("SemilatticeSup.toMax", "Lattice.toSemilatticeSup",
                 "ConditionallyCompleteLattice.toLattice",
                 "CompleteLattice.toConditionallyCompleteLattice",
                 "CompleteBooleanAlgebra.toCompleteLattice",
                 "CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra"):
        app = old.nodes[i]
        if app[0] != "app" or old.nodes[app[1]][0] != "app":
            return False
        _, fn, typ = old.nodes[app[1]]
        if old.nodes[fn] != ["const", proj, *levels]:
            return False
        st = old.nodes[typ]
        if (st[0] != "app" or old.nodes[st[1]] != ["const", "Set", *levels]
                or old.nodes[st[2]] != element):
            return False
        i = app[2]
    leaf = old.nodes[i]
    return (leaf[0] == "app" and old.nodes[leaf[2]] == element and
            old.nodes[leaf[1]] == ["const", "Set.instCompleteAtomicBooleanAlgebra", *levels])


def classify(old, new, left, right, name):
    if left is None and right is None:
        return "-"
    require(None not in (left, right), f"missing expression in {name}")
    changes, stack = set(), [(left, right)]
    while stack:
        i, j = stack.pop()
        if old.digest(i) == new.digest(j):
            continue
        a, b = old.nodes[i], new.nodes[j]
        if a[0] == b[0] == "const" and a[2:] == b[2:] and (a[1], b[1]) in RENAMES:
            changes.add(RENAMES[a[1], b[1]])
            continue
        if set_max_instance(old, new, i, j):
            changes.add("setMax")
            continue
        n = CHILDREN.get(a[0])
        if n and a[:n] == b[:n]:
            stack.extend(zip(a[n:], b[n:], strict=True))
            continue
        if (a[0] == b[0] and a[0] in ("lam", "forall", "let") and a[2] == b[2]
                and all("._hygCtx._hyg." in r[1] for r in (a, b))
                and a[1].split("._@.")[0] == b[1].split("._@.")[0]):
            changes.add("hygiene")
            stack.extend(zip(a[n:], b[n:], strict=True))
            continue
        raise SystemExit(f"unexpected change in {name}: {a} -> {b}")
    return "+".join(sorted(changes)) or "same"


def compare(out):
    snapshots = [json.loads((out / f"{n}.json").read_text()) for n in (50, 51, 52)]
    data = [Dump(out / f"{n}.jsonl") for n in (50, 51, 52)]
    sources = set(snapshots[0]["sources"])
    closure = data[0].closure(sources)
    roots = {line.split()[-1] for line in git(
        "show", R51 + ":test/independent/IlmanenFlowAxioms.lean").splitlines()
             if line.startswith("#print axioms ")}
    require(len(sources) == 819 and len(roots) == 28, "incomplete source or root set")
    require(len(closure) == 992, "incomplete dependency set")
    visible = set(snapshots[0]["LeanGeometry"])
    require(len(visible) == 634 and roots <= visible, "missing public audit root")
    prefix = "LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.RadialCoareaKernel."
    moved = {prefix + "weighted_curvatureEstimate", prefix + "ae_regularBall_curvature_upper_bound"}
    for i, (snapshot, dump) in enumerate(zip(snapshots, data)):
        require(set(snapshot["sources"]) == sources, f"source set differs at R{50 + i}")
        require(dump.closure(sources) == closure, f"dependency set differs at R{50 + i}")
        require(set(snapshot["LeanGeometry"]) == visible, f"root visibility differs at R{50 + i}")
        for mod in LEGACY:
            old = set(snapshots[0][mod])
            require(set(snapshot[mod]) == (old - moved if i else old),
                    f"unexplained direct-import difference in {mod}")
    require(moved <= set(snapshots[0]["ProperLocalCurvatureEstimate"]), "missing moved lemmas")
    require(prefix + "weighted_curvatureEstimate" in snapshots[0]["SharpMaterialRadialAbsorption"],
            "missing old direct import")
    rows = []
    for name in sorted(closure):
        before, after, last = [dump.decls[name] for dump in data]
        role = "root" if name in roots else "source" if name in sources else "dependency"
        access = "private" if before.private else "root" if name in visible else (
            "module" if name in sources else "unprobed")
        hashes = [dump.fingerprint(name) for dump in data]
        require(hashes[1] == hashes[2], f"R51 to R52 change in {name}")
        require((before.kind, before.private, before.levels, before.constructors) ==
                (after.kind, after.private, after.levels, after.constructors),
                f"declaration properties differ in {name}")
        typ = classify(data[0], data[1], before.type, after.type, name)
        body = classify(data[0], data[1], before.body, after.body, name)
        rows.append([name, role, before.kind, access, before.site(), after.site(), last.site(),
                     typ, body, hashes[1], "-" if hashes[0] == hashes[1] else hashes[0]])
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["name", "role", "kind", "access", "R50", "R51", "R52", "type50to51",
                     "body50to51", "sha256_51and52", "sha256_50_if_different"])
    writer.writerows(rows)
    print(len(rows), Counter((r[7], r[8]) for r in rows), file=sys.stderr)



def check_one(out, rev):
    """Check a single extraction against the published ledger, even without R50."""
    snapshot = json.loads((out / f"{rev}.json").read_text())
    dump = Dump(out / f"{rev}.jsonl")
    with (HERE.parents[1] / "docs/ilmanen-migration.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    sources = {r["name"] for r in rows if r["role"] != "dependency"}
    visible = {r["name"] for r in rows if r["access"] == "root"}
    require(set(snapshot["sources"]) == sources, "source set mismatch")
    require(set(snapshot["LeanGeometry"]) == visible, "visibility mismatch")
    require(dump.closure(sources) == {r["name"] for r in rows}, "dependency set mismatch")
    for row in rows:
        name = row["name"]
        value = row["sha256_51and52"]
        if rev == 50 and row["sha256_50_if_different"] != "-":
            value = row["sha256_50_if_different"]
        require(dump.decls[name].site() == row[f"R{rev}"], f"location mismatch in {name}")
        require(dump.fingerprint(name) == value, f"fingerprint mismatch in {name}")
    print(f"R{rev}: {len(rows)} fingerprints, {len(visible)} aggregate imports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--extract", action="store_true")
    action.add_argument("--check-one", type=int, choices=[50, 51, 52])
    args = parser.parse_args()
    if args.extract:
        extract(args.output.resolve())
    elif args.check_one:
        check_one(args.output.resolve(), args.check_one)
    else:
        compare(args.output.resolve())
