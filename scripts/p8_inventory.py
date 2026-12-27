"""Reconcile P8's active sources with their compiled declarations. See docs/p8-inventory.md."""

import argparse
from collections import defaultdict, deque
import csv
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from . import check_imports, ci_scope, public_interface, retirement
else:
    import check_imports, ci_scope, public_interface, retirement


KAWA, BRIDGE = retirement.KAWA, retirement.BRIDGE
COMPAT = "LeanGeometry/Compat"
SOURCE = "41b9f83f82b9b9f058e908204d0cb4e05916b116"
BASE = "a6d0c3930d7b0a6a75501775e6d28d19f2d80874"
# Proposed anchors for tests and shared tools. No tests are registered by this script.
PROBES = {
    KAWA: ("LeanWorkspace.KAWA.ComponentPotential", "KAWA.exists_ddC_of_connected"),
    BRIDGE: ("KawaQin.CalabiYau",
             "KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero"),
}
ROOTS = {KAWA: "KAWANegative", BRIDGE: "KawaQin"}
DRIVERS = {KAWA: "KAWATest", BRIDGE: "KawaQinTests"}
TITLES = {"LeanWorkspace.KAWA.RealMetric": "Real metric of a Kähler form",
          "LeanGeometry.Compat.Varifold.Density": "Stationarity and curvature imports"}

# Provisional homes for the old modules. Split mixed material at declaration review.
COMPLEX = """
AnalyticEquivalence AnalyticOperations AnalyticSet CanonicalLine Cartan ChartHessian
ChartJacobian ClosedForms ExactForms ExteriorWedge FiberAdjunction FiberAtlas FiberJacobian
HolomorphicSubmersion Irreducible LeviTransform LogJacobian VolumeFrame VolumeWedge Wirtinger
""".split()
ANALYSIS = """
ConeTime DeterminantOrder HilbertSchmidt HolderShift JacobiDet JetCompactness Maclaurin
MaclaurinBounds MaclaurinMatrix ParameterIntegral PolynomialIntegral PositivePolynomial
PrimitiveForms SpectralEstimate Symmetric
""".split()
METRIC = "FlatGeometry FlatTorus GHClose GHConverges GromovHausdorff LengthComparison TorusWinding".split()
KAHLER = """
Bisectional BisectionalChange Boundary ChartMaximum ChernCurvature ChernSymmetry
ClosedFormCompactness ComponentPotential CurvatureChange CurvatureNorm CurvatureScale
DualField FirstChern FormOpen GlobalPotential KahlerClass KahlerCoordinates KahlerDual
KahlerVolume LocalMetric LoweredCurvature MetricConjugate MetricDensity MetricGradient
MetricLogDerivative MetricOrder MetricTrace MetricTraceDet MetricTracePositive Nef
NegativeEinstein Pluriharmonic PositiveForms PositiveOpen RealGradient RealGram RealMetric
RealModel RelativeDet RicciContraction RicciScale TraceContraction TraceDivergence
TraceRigidity Volume VolumeRicci
""".split()
QIN_KAHLER = """
Big ComponentTrace Disconnected Intersections Mixed Monotonicity NefRigidity NefTrace
Potential Stokes TopPower VolumeRatio VolumeRigidity WedgeExpansion WedgeSymmetry
""".split()


def destination(module):
    if module.startswith("LeanGeometry.Compat."):
        return module.replace(".Compat.", ".Bridges.")
    stem = module.split(".")[-1]
    if module in ("KAWANegative", "KawaQin", "LeanWorkspace.KAWA"):
        # Import-only roots need an anchor that contributes real declarations.
        stem = {"KAWANegative": "NegativeClass", "KawaQin": "CalabiYau",
                "LeanWorkspace.KAWA": "FlowEquation"}[module]
    elif module.startswith("KawaQin."):
        if stem in ("Divergence", "DualField", "Gradient", "Scalar", "VolumeNormalization"):
            return "LeanGeometry.Bridges.Kahler." + stem
        if stem in QIN_KAHLER:
            return "LeanGeometry.Geometry.Kahler." + stem
        if stem == "Coefficient":
            return "LeanGeometry.Analysis.Polynomial.Coefficient"
    elif stem in COMPLEX:
        return "LeanGeometry.Geometry.Complex." + stem
    elif stem in METRIC:
        return "LeanGeometry.Geometry.Metric." + stem
    elif stem in ANALYSIS:
        return "LeanGeometry.Analysis." + stem
    elif stem in KAHLER:
        return "LeanGeometry.Geometry.Kahler." + stem
    return "LeanGeometry.KahlerRicciFlow." + stem


def test_name(package, path):
    kind = "Lecture" if package == KAWA else "Integration"
    parts = re.split(r"[/_-]", path.removeprefix(package + "/").removesuffix(".txt"))
    return "LeanGeometryTests.Kahler." + kind + "." + ".".join(p[0].upper() + p[1:] for p in parts)


def authors(tree):
    log = tree.git("log", "--format=author %an", "--name-only", "--no-renames",
                   tree.rev, "--", KAWA, COMPAT).decode()
    names = defaultdict(set)
    for line in log.splitlines():
        if line.startswith("author "):
            author = line[7:]
        elif line:
            names[line].add(author)
    return {p: sorted(group) for p, group in names.items()}


def headers(tree, paths):
    # Feed the pinned blobs, including stdin clients, to Lean's header parser.
    with tempfile.TemporaryDirectory() as tmp:
        files, sources = {}, {}
        for i, path in enumerate(sorted(paths)):
            files[path] = Path(tmp) / f"{i}.lean"
            sources[path] = tree.text(path)
            files[path].write_text(sources[path], encoding="utf-8")
        return check_imports.imports(files), sources


def paper(tree, package, base, modules):
    tag = "qin-" if package == BRIDGE else ""
    audit = KAWA + "/docs/" + tag
    public = {}
    for row in tree.text(audit + "axioms.tsv").splitlines()[1:]:
        module, name, visibility, axioms = row.split("\t")
        decls = modules[module]["declarations"]
        if (modules[module]["owner"] != package or name in decls
                or visibility not in ("public", "private")):
            raise ValueError(f"Unexpected audit row: {row}")
        decls[name] = dict(visibility=visibility, axioms=[] if axioms == "[]" else axioms.split(", "))
        key = module + "::" + name
        if visibility == "public":
            public[key] = name
    mod, probe = PROBES[package]
    if mod + "::" + probe not in public:
        raise ValueError(f"Missing probe for {package}")
    files, tests = {}, []
    for path in sorted(retirement.inputs(tree, package)):
        if path.endswith(".txt"):
            files[path] = test_name(package, path)
            tests.append(files[path])
        elif "/scripts/" in path or path.endswith("/" + DRIVERS[package] + ".lean"):
            files[path] = destination(mod)
        else:
            files[path] = destination(path.removeprefix(package + "/")[:-5].replace("/", "."))
    retirement.modules(tests, "LeanGeometryTests")
    retirement.modules(sorted(set(files.values()) - set(tests)), "LeanGeometry")
    record = dict(source=base, files=files, tests=tests, declarations=public,
                  probe=destination(mod) + "::" + probe,
                  client="test/independent/" + ("KahlerLecture" if package == KAWA
                                                else "KahlerIntegration") + ".lean")
    retirement.historical(tree, package, record)
    record.update(audit=[audit + s for s in ("axioms.tsv", "edges.tsv")],
                  owned={p: oid.decode() for p, (_, _, oid) in tree.owned(package).items()})
    return record


def passages(tree, modules):
    rows = csv.DictReader(tree.text(KAWA + "/docs/progress.tsv").splitlines(),
                          delimiter="\t", quoting=csv.QUOTE_NONE)
    items = {}
    for i, row in enumerate(rows, 2):
        item = row["ID"]
        items[item] = {k: row[k] for k in ("page", "pdfLine", "statementEnd", "proofEnd",
                                          "texLines", "status", "prerequisites")}
        items[item]["line"] = i
        for name, link in zip(row["declarations"].split(), row["sourceLinks"].split(), strict=True):
            if name == link == "—":
                continue
            path, line = link.removeprefix("../").split("#L")
            module = path.removeprefix("QinBridge/")[:-5].replace("/", ".")
            decl = modules[module]["declarations"][name]
            decl.setdefault("passages", {})[item] = int(line)
    return items


def compiled(paths, modules, clients):
    """Keep each provider's own body, even for identical public names."""
    seen = set()
    drivers = {name: owner + "/" + name + ".lean" for owner, name in DRIVERS.items()}
    for path in paths:
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                mod, rows = json.loads(line)
                if mod in seen:
                    raise ValueError(f"Duplicate module: {mod}")
                seen.add(mod)
                if mod in drivers:
                    driver = clients[drivers[mod]]
                    driver["module"] = mod
                    driver["declarations"] = {n: sorted(uses) for n, _, uses in rows}
                    continue
                decls = modules[mod]["declarations"]
                for name, private, uses in rows:
                    if modules[mod]["owner"] == COMPAT and private:
                        decls.setdefault(name, dict(visibility="private"))
                    record = decls[name]
                    if "uses" in record or private != (record["visibility"] == "private"):
                        raise ValueError(f"Duplicate or mismatched provider: {mod}::{name}")
                    record["uses"] = sorted(uses)
                if len(decls) != len(rows):
                    raise ValueError(f"Incomplete compiled rows: {mod}")
    if missing := (modules.keys() | drivers.keys()) - seen:
        raise ValueError(f"Missing compiled modules: {sorted(missing)}")


def check_edges(tree, package, record, modules):
    audit = tree.text(record["audit"][1]).splitlines()[1:]
    reported = {tuple(row.split("\t")) for row in audit}
    rows = [m["declarations"] for m in modules.values() if m["owner"] == package]
    owned = {name for group in rows for name in group}
    # Mirror checks/edges.txt. The child excludes references to private parent helpers.
    edges = {(name, dep) for group in rows for name, decl in group.items() for dep in decl["uses"]
             if dep in owned or (package == BRIDGE and dep.startswith("KAWA."))}
    if len(reported) != len(audit) or reported != edges:
        raise ValueError(f"{package}: differing audit edges: {sorted(reported ^ edges)[:5]}")
    record["audit_edges"] = len(edges)
    if package == BRIDGE:
        parent = {name for m in modules.values() if m["owner"] == KAWA
                  for name in m["declarations"]}
        record["extra_parent_edges"] = sorted(
            (mod + "::" + name, dep)
            for mod, m in modules.items() if m["owner"] == BRIDGE
            for name, decl in m["declarations"].items() for dep in decl["uses"]
            if dep in parent and (name, dep) not in edges)


def compat_exports(snapshot, tree, modules, lean):
    head, graph, names = public_interface.read_snapshot(snapshot)

    def digest(path):
        return hashlib.sha256(tree.text(path).encode()).hexdigest()

    driver = "scripts/PublicInterface.lean"
    inputs = ("lake-manifest.json", "lakefile.toml", "lean-toolchain")
    if (head["lean"] != lean or head["driver"] != digest(driver)
            or head["inputs"] != {path: digest(path) for path in inputs}
            or tree.git("diff", "--name-only", ci_scope.commit(head["revision"]), tree.rev,
                        "--", "LeanGeometry", "LeanGeometry.lean", "external", driver, *inputs)):
        raise ValueError("Different compiler or library inputs in public export")
    for name, providers in names.items():
        for module, (signature, axioms) in providers.items():
            if module.startswith("LeanGeometry.Compat."):
                modules[module]["declarations"][name] = dict(visibility="public", type=signature,
                                                            axioms=axioms)
    for name, data in modules.items():
        if data["owner"] == COMPAT:
            data["exports"] = graph[name]
    return head["revision"]


def capture_tests(modules, paths, graph, sources):
    names = defaultdict(list)
    for mod, data in modules.items():
        for name, decl in data["declarations"].items():
            if decl["visibility"] == "public":
                names[name].append(mod)
    tests = {}
    for path in sorted(paths):
        text = sources[path]
        tests[path] = dict(imports=sorted(graph[path]), examples=len(re.findall(
            r"^example\b", text, re.MULTILINE)))
        # A token in a behavior example is a lead only. Do not infer a Lean use or a test pass.
        tokens = set(re.findall(r"[\w.']+", text))
        for name, providers in names.items():
            if name in tokens or (path.startswith(KAWA + "/")
                                  and name.removeprefix("KAWA.") in tokens):
                for mod in providers:
                    modules[mod]["declarations"][name].setdefault("mentions", []).append(path)
        for raw in re.findall(r"^assert_no_sorry\s+(\S+)", text, re.MULTILINE):
            name = "KAWA." + raw if path.startswith(KAWA + "/") and raw not in names else raw
            for mod in names.get(name, []):
                modules[mod]["declarations"][name].setdefault("assertions", []).append(path)
    return tests


def coverage(modules, owner):
    groups = [m["declarations"] for m in modules.values() if m["owner"] == owner]
    rows = [d for group in groups for d in group.values()]
    public = [d for d in rows if d["visibility"] == "public"]
    counts = dict(modules=len(groups), public=len(public), private=len(rows) - len(public),
                  uses=sum(len(d["uses"]) for d in rows))
    for field in ("passages", "mentions", "assertions"):
        counts[field] = sum(field in d for d in public)
    return counts


def context(modules):
    """Trace supporting results to a checklist entry via unambiguous dependency names."""
    providers = defaultdict(list)
    queue = deque()
    for mod, group in modules.items():
        for name, decl in group["declarations"].items():
            providers[name].append(mod)
            if "passages" in decl:
                queue.append([(mod, name)])
    visited = set()
    # Breadth first. Only the first observed chain for an unindexed module is needed.
    while queue:
        chain = queue.popleft()
        mod, name = chain[-1]
        if (mod, name) in visited:
            continue
        visited.add((mod, name))
        group = modules[mod]
        if len(chain) > 1 and not any("passages" in d for d in group["declarations"].values()):
            group.setdefault("supports", [m + "::" + n for m, n in chain])
        for dep in group["declarations"][name]["uses"]:
            if len(providers.get(dep, ())) == 1:
                queue.append([*chain, (providers[dep][0], dep)])


def inventory(snapshot, uses, source=SOURCE, base=BASE):
    tree = retirement.Tree(ci_scope.git, ci_scope.commit(source))
    lean = subprocess.check_output(["lean", "--githash"], text=True).strip()
    credits = authors(tree)
    packages = (KAWA, BRIDGE)
    files = {p: owner for owner in packages for p in retirement.inputs(tree, owner)}
    files.update({p: COMPAT for p in tree.owned(COMPAT) if p.endswith(".lean")})
    tests = {p for p in files if p.endswith(".txt")}
    tests.update(owner + "/" + name + ".lean" for owner, name in DRIVERS.items())
    root = {p for p in tree.files if p.endswith(".lean") and
            p.startswith(("LeanGeometry/", "LeanGeometry.lean", "test/", "examples/starter/"))}
    tests.update(p for p in root if p.startswith(("test/", "examples/")))
    graph, sources = headers(tree, root | {p for p in files if p.endswith((".lean", ".txt"))})
    modules = {}
    users = defaultdict(list)
    for path, deps in graph.items():
        for dep in deps:
            users[dep].append(path)
    for path, owner in sorted(files.items()):
        if path in tests or "/scripts/" in path:
            continue
        name = path.removeprefix(owner + "/" if owner != COMPAT else "")[:-5].replace("/", ".")
        title = re.search(r"^(?:/-! )?# (.+?)(?: -/)?$", sources[path], re.MULTILINE)
        evidence = KAWA + "/docs/Verification.md"
        if owner == COMPAT:
            evidence = ("docs/elliptic-integration.md" if ".PDE." in name
                        else "docs/knowledge-map.md")
        modules[name] = dict(path=path, owner=owner, imports=sorted(graph[path]),
                             direct_users=sorted(users[name]), import_all=re.findall(
                                 r"^import all (\S+)", sources[path], re.MULTILINE),
                             git_authors=credits[path], declarations={}, candidate=destination(name),
                             evidence=evidence, subject=title[1] if title else TITLES.get(name, name))
    local = {m: set(data["imports"]) & modules.keys() for m, data in modules.items()}
    order = list(TopologicalSorter({m: sorted(v) for m, v in local.items()}).static_order())
    records = {}
    for owner in packages:
        if not tree.config(owner) or owner in tree.registry:
            raise ValueError(f"Expected active package: {owner}")
        closure = check_imports.closure(local, ROOTS[owner])
        expected = {m for m, d in modules.items() if d["owner"] == owner}
        if expected - closure:
            raise ValueError(f"Orphan sources: {expected - closure}")
        records[owner] = paper(tree, owner, ci_scope.commit(base), modules)
    tests_planned = [t for record in records.values() for t in record["tests"]]
    retirement.modules(tests_planned, "LeanGeometryTests")
    items = passages(tree, modules)
    export = compat_exports(snapshot, tree, modules, lean)
    clients = capture_tests(modules, tests, graph, sources)
    compiled(uses, modules, clients)
    for owner, record in records.items():
        check_edges(tree, owner, record, modules)
    context(modules)
    return dict(source=tree.rev, lean=lean, public_export=export, modules=modules, papers=records,
                order=order, clients=clients, passages=items,
                coverage={owner: coverage(modules, owner) for owner in (*packages, COMPAT)})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("snapshot", type=Path)
    cli.add_argument("uses", type=Path, nargs="+")
    cli.add_argument("--source", default=SOURCE)
    cli.add_argument("--base", default=BASE)
    data = inventory(**vars(cli.parse_args()))
    print(json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")))
