"""Read retirement data from Git. Only the unprivileged build job runs the derived commands."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib


KAWA = "papers/Tosatti-KAWA"
BRIDGE = KAWA + "/QinBridge"
MANIFEST = "docs/package-retirements.json"
# These decisions belong to the deployed checker. No PR-supplied exemptions.
SUCCESSORS = {
    "compat/openga": ("external/openga", "OpenGALib"),
    "compat/qin": ("external/differential-geometry", "DifferentialGeometry"),
    BRIDGE: ("main", "LeanGeometry"),
    KAWA: ("main", "LeanGeometry"),
}
CONFIGS = ("lakefile.toml", "lakefile.lean")
ADAPTERS = {"compat/openga": "OpenGACompat", "compat/qin": "QinCompat"}
AUDIT = "scripts/RetirementAudit.lean"


def unique(pairs):
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("Duplicate key in retirement inputs.")
    return data


def digest(entry):
    data = json.dumps(entry, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(data.encode()).hexdigest()


class Tree:
    """Only tracked regular blobs are admissible. Never resolve checkout paths."""

    def __init__(self, git, rev):
        self.git = git
        self.rev = rev
        self.files = {}
        records = git("ls-tree", "--full-tree", "-rz", rev).split(b"\0")
        if records.pop():
            raise ValueError("Truncated retirement inventory.")
        for record in records:
            meta, path = record.split(b"\t", 1)
            mode, kind, oid = meta.split()
            name = os.fsdecode(path)
            if not name or name in self.files:
                raise ValueError("Invalid retirement inventory.")
            self.files[name] = (mode, kind, oid)
        self.registry = self.json(MANIFEST) if MANIFEST in self.files else {}
        if not isinstance(self.registry, dict) or self.registry.keys() - SUCCESSORS.keys():
            raise ValueError("Unknown package retirement.")

    def blob(self, path):
        mode, kind, oid = self.files.get(path, (None, None, None))
        if mode not in (b"100644", b"100755") or kind != b"blob":
            raise ValueError(f"Missing regular retirement input {path}.")
        return oid.decode("ascii")

    def text(self, path):
        text = self.git("cat-file", "blob", self.blob(path)).decode()
        if not text.strip():
            raise ValueError(f"Empty retirement input {path}.")
        return text

    def json(self, path):
        return json.loads(self.text(path), object_pairs_hook=unique)

    def config(self, package):
        found = [package + "/" + f for f in CONFIGS if package + "/" + f in self.files]
        if len(found) > 1:
            raise ValueError(f"Ambiguous Lake configuration for {package}.")
        if found:
            self.text(found[0])
        return bool(found)

    def owned(self, package):
        return {p: meta for p, meta in self.files.items() if p.startswith(package + "/")
                and not (package == KAWA and p.startswith(BRIDGE + "/"))}


def inputs(tree, package):
    return {p for p in tree.owned(package)
            if p.rsplit("/", 1)[-1] not in CONFIGS and (
                p.endswith((".lean", ".py", ".patch")) or
                p.endswith(".txt") and p.rpartition("/")[0] in
                {package + "/checks", package + "/review"})}


def historical(tree, package, entry):
    source = entry["source"]
    if (not isinstance(source, str) or not re.fullmatch("[0-9a-f]{40}", source)
            or tree.git("merge-base", "--all", source, tree.rev).decode().strip() != source):
        raise ValueError(f"Unverified historical revision for {package}.")
    old = tree if source == tree.rev else Tree(tree.git, source)
    if old.owned(package) != tree.owned(package):
        raise ValueError(f"Historical tree differs from the retiring {package}.")
    originals = inputs(tree, package)
    if not originals or set(entry["files"]) != originals:
        raise ValueError(f"Incomplete source and client mapping for {package}.")
    public = set()
    if package in (KAWA, BRIDGE):
        table = KAWA + "/docs/" + ("qin-" if package == BRIDGE else "") + "axioms.tsv"
        edges = table.replace("axioms.tsv", "edges.tsv")
        if (any(old.files.get(p) != tree.files.get(p) for p in (table, edges))
                or not tree.text(edges).startswith("declaration\tuses\n")):
            raise ValueError(f"Historical audit changed for {package}.")
        clients = [entry["files"][path] for path in originals if path.endswith(".txt")]
        if not clients or len(clients) != len(set(clients)) or set(clients) - set(entry["tests"]):
            raise ValueError(f"Expected a registered replacement test for each old client of {package}.")
        header, *rows = tree.text(table).splitlines()
        if header != "module\tdeclaration\tvisibility\taxioms":
            raise ValueError(f"Invalid historical audit for {package}.")
        for row in rows:
            module, name, visibility, _ = row.split("\t")
            if visibility == "public":
                public.add(module + "::" + name)
        if not public:
            raise ValueError(f"Empty historical interface for {package}.")
    else:
        # Retain at least the old generated entry points under their upstream
        # names. Read the pinned Lake syntax as data and reject unknown forms.
        config = old.text(package + "/lakefile.lean")
        roots = re.findall(r"(?m)^\s*roots\s*:=\s*#\[(.*?)\]", config, re.DOTALL)
        if len(roots) != 1:
            raise ValueError(f"Missing historical roots for {package}.")
        prefix = chr(96) + ADAPTERS[package] + "."
        for token in roots[0].strip().rstrip(",").split(","):
            token = token.strip()
            name = SUCCESSORS[package][1] + "." + token.removeprefix(prefix)
            if not token.startswith(prefix) or name not in entry["modules"]:
                raise ValueError(f"Missing historical root {token} for {package}.")
    if set(entry["declarations"]) != public:
        raise ValueError(f"Incomplete historical interface for {package}.")


def live_adapter(tree, package):
    name = ADAPTERS[package]
    for records, key in ((tomllib.loads(tree.text("lakefile.toml"))["require"], "path"),
                         (tree.json("lake-manifest.json")["packages"], "dir")):
        matches = [p for p in records if p.get("name") == name or p.get(key) == package]
        if (len(matches) != 1 or matches[0].get("name") != name or matches[0].get(key) != package
                or key == "dir" and (matches[0].get("type") != "path" or matches[0].get("inherited"))):
            raise ValueError(f"Removed active registration for {package}.")


def module_path(module):
    return module.replace(".", "/") + ".lean"


def library(config, name, directory="."):
    libs = [lib for lib in config["lean_lib"] if lib["name"] == name]
    if (len(libs) != 1 or libs[0].get("srcDir", ".") != directory
            or config.get("srcDir", ".") != "."
            or config.get("manifestFile", "lake-manifest.json") != "lake-manifest.json"):
        raise ValueError(f"Unexpected source or lock routing for {name}.")
    return libs[0]


def header(text):
    """Only the leading plain import block can register a test or probe."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if lines[:1] == ["module"]:
        lines.pop(0)
    imports = set()
    while lines and re.fullmatch(r"(?:public )?import [\w.']+", lines[0]):
        imports.add(lines.pop(0).split()[-1])
    return imports, lines


def modules(values, root):
    if (not isinstance(values, list) or not values or not all(
            isinstance(v, str) and re.fullmatch(root + r"(?:\.[A-Za-z_][A-Za-z0-9_']*)+", v)
            for v in values) or len(set(values)) != len(values)):
        raise ValueError(f"Expected distinct {root} modules.")


def current_exercise(text, path):
    """Reject inert clients. Lean checks elaboration and reviewers judge the application."""
    # Do not mistake prose or quoted commands for a test. Block comments nest.
    # In a raw string a quote only closes the literal with its matching hashes.
    token = re.compile(r'''/-|--[^\n]*|(?<![\w'])r(#*)".*?"\1|'"'|"(?:[^"\\]|\\.)*"|«[^»]*»''', re.S)
    block = re.compile(r'/-|-/')
    parts = []
    pos = depth = 0
    while match := (block if depth else token).search(text, pos):
        if not depth:
            # Distinct literals can distinguish two guards. Keep them on one line.
            literal = " " if match[0].startswith(('/-', '--')) else repr(match[0])
            parts.extend((text[pos:match.start()], literal))
        if match[0] == "/-":
            depth += 1
        elif match[0] == "-/":
            depth -= 1
        pos = match.end()
    source = "".join(parts) + text[pos:]
    use = re.search(r"(?m)^[ \t]*(?:(?:@\[[^\]\n]*\]|private|public|protected|noncomputable)[ \t]+)*"
                    r"(?:example|theorem|lemma|#guard)\b", source)
    if depth or not use or not re.search(r"(?m)^[ \t]*(?:(?:public|meta)\s+)*import\s+", source[:use.start()]):
        raise ValueError(f"Missing independent replacement exercise in {path}.")
    return " ".join(source[use.start():].split())


def successor(tree, package, entry, *, initial, previous=None):
    dest, root = SUCCESSORS[package]
    if (not isinstance(entry, dict) or entry.keys() != {
            "source", "destination", "modules", "files", "declarations", "tests", "client", "probe"}
            or entry["destination"] != dest):
        raise ValueError(f"Invalid retirement or destination for {package}.")
    live = entry["modules"]
    modules(live, root)
    modules(entry["tests"], "LeanGeometryTests")
    if (not isinstance(entry["files"], dict) or not entry["files"]
            or not all(m in (entry["tests"] if p.endswith(".txt") else live)
                       for p, m in entry["files"].items())
            or not isinstance(entry["declarations"], dict)
            or not all(isinstance(s, str) and s for s in entry["declarations"].values())):
        raise ValueError(f"Invalid migration mapping for {package}.")
    if "lakefile.lean" in tree.files:
        raise ValueError("Unexpected second root configuration.")
    config = tomllib.loads(tree.text("lakefile.toml"))
    library(config, "LeanGeometry")
    library(config, "LeanGeometryTests", "test")
    if config.get("testDriver") != "LeanGeometryTests" or "LeanGeometry" not in config["defaultTargets"]:
        raise ValueError("Missing active root build or test driver.")
    if dest != "main":
        deps = config.get("require", [])
        lock = tree.json("lake-manifest.json")["packages"]
        old = ADAPTERS[package]
        for records, key in ((deps, "path"), (lock, "dir")):
            matches = [p for p in records if p.get("name") == root or p.get(key) == dest]
            if (len(matches) != 1 or matches[0].get("name") != root or matches[0].get(key) != dest
                    or any(p.get("name") == old or p.get(key) == package for p in records)
                    or matches[0].get("configFile", "lakefile.toml") != "lakefile.toml"
                    or "git" in matches[0]
                    or (key == "dir" and (matches[0].get("type") != "path"
                                          or matches[0].get("inherited", False)))):
                raise ValueError(f"Missing or conflicting direct replacement {dest}.")
        tree.config(dest)
        config = tomllib.loads(tree.text(dest + "/lakefile.toml"))
        roots = library(config, root)["roots"]
        if (config["name"] != root or set(live) - set(roots)
                or initial and sorted(roots) != sorted(live)):
            raise ValueError(f"Expected the complete maintained module list for {dest}.")
    client = entry["client"]
    if (not isinstance(client, str)
            or not re.fullmatch(r"test/independent/[A-Za-z0-9_]+\.lean", client)):
        raise ValueError(f"Expected an independent Lean client for {package}.")
    module, _, name = entry["probe"].partition("::")
    if (module not in live or not re.fullmatch(r"[\w.']+", name)
            or entry["declarations"] and name not in entry["declarations"].values()):
        raise ValueError("Expected a mapped replacement probe.")
    prefix = "" if dest == "main" else dest + "/"
    clients = [client, *("test/" + module_path(m) for m in entry["tests"])]
    if not initial:
        # Keep the public import and real clients. Lean checks current registration,
        # use and axiom safety. Historical providers and probe syntax describe the move.
        tree.text(prefix + module_path(module))
        tree.text("test/LeanGeometryTests.lean")
        # Compare against the whole group if any client changed. A push without
        # a known predecessor must check every group.
        if (previous and previous.rev != tree.rev
                and all(previous.blob(p) == tree.blob(p) for p in clients)):
            return
        exercises = {current_exercise(tree.text(p), p) for p in clients}
        if len(exercises) != len(clients):
            raise ValueError(f"Duplicate replacement exercise for {package}.")
        return
    for provider in live:
        path = prefix + module_path(provider)
        if not re.search(r"(?m)^(?!(?:--|/-|import |module$|public import ))\w", tree.text(path)):
            raise ValueError(f"Empty replacement source {path}.")
    driver, _ = header(tree.text("test/LeanGeometryTests.lean"))
    for test in entry["tests"]:
        if test not in driver:
            raise ValueError(f"Unregistered replacement test {test}.")
    # A fixed prefix avoids attempting to parse arbitrary Lean strings or comments.
    exercises = set()
    for path in clients:
        imports, lines = header(tree.text(path))
        if module not in imports or lines[:1] != ["#check " + name]:
            raise ValueError(f"Missing direct replacement probe in {path}.")
        if len(lines) < 2 or not re.match(r"^(?:example|theorem|lemma|#guard)\b", lines[1]):
            raise ValueError(f"Missing independent replacement exercise in {path}.")
        body = " ".join(" ".join(lines[1:]).split())
        if body in exercises:
            raise ValueError(f"Duplicate replacement exercise in {path}.")
        exercises.add(body)


def transitions(before, after):
    """Compute obligations from the old tree, never from a candidate allow-list."""
    old, registry = before.registry, after.registry
    if any(registry.get(p) != entry for p, entry in old.items()):
        raise ValueError("Prior retirement records must remain intact.")
    retired, mapped = {}, {}
    for package in SUCCESSORS:
        was, active = before.config(package), after.config(package)
        if package in registry:
            if active or inputs(after, package) or any(
                    package + "/" + name in after.files for name in ("lake-manifest.json", "lean-toolchain")):
                raise ValueError(f"Retired project still active or partially removed: {package}.")
            if package == KAWA and BRIDGE not in registry:
                raise ValueError("Retire QinBridge before or with its parent.")
            entry = registry[package]
            try:
                successor(after, package, entry, initial=package not in old, previous=before)
                for key, target in entry["declarations"].items():
                    name = key.partition("::")[2]
                    if mapped.setdefault(target, name) != name:
                        raise ValueError(f"Different historical declarations collapse to {target}.")
                if package not in old:
                    if not was:
                        raise ValueError(f"No active historical package {package}.")
                    historical(before, package, entry)
                    retired[package] = entry
            except (KeyError, TypeError, AttributeError) as error:
                raise ValueError(f"Malformed retirement inputs for {package}.") from error
        elif was and not active:
            raise ValueError(f"Missing {MANIFEST} entry for {package}.")
        elif was:
            if package in ADAPTERS:
                try:
                    live_adapter(after, package)
                except (KeyError, TypeError, AttributeError) as error:
                    raise ValueError(f"Invalid active registration for {package}.") from error
            for suffix in (".lean", ".patch", ".py"):
                if (any(p.endswith(suffix) for p in inputs(before, package))
                        and not any(p.endswith(suffix) for p in inputs(after, package))):
                    raise ValueError(f"Empty placeholder package {package}.")
    return retired


def deployed(git, sha):
    tree = Tree(git, sha)
    transitions(tree, tree)
    for package, entry in tree.registry.items():
        source = entry["source"]
        if (not isinstance(source, str) or not re.fullmatch("[0-9a-f]{40}", source)
                or git("merge-base", "--all", source, sha).decode().strip() != source):
            raise ValueError("Invalid deployed retirement source.")
        origin = Tree(git, source)
        if not origin.config(package):
            raise ValueError("Missing deployed retirement source.")
        historical(origin, package, entry)
    return tree.registry


def verify_integration(git, head, merge, entries):
    if not entries:
        return
    # Integration can include unrelated work. Require a refreshed review if
    # merging changed any input to the replacement checks.
    paths = {MANIFEST, "lakefile.toml", "lake-manifest.json", "lean-toolchain",
             "test/LeanGeometryTests.lean", AUDIT}
    for entry in entries.values():
        dest = entry["destination"]
        if dest != "main":
            paths.add(dest + "/lakefile.toml")
        paths.add(entry["client"])
        paths.update("test/" + module_path(m) for m in entry["tests"])
        paths.update(("" if dest == "main" else dest + "/") + module_path(m) for m in entry["modules"])
    changed = git("diff", "--name-only", "--no-renames", "--no-ext-diff", "--no-relative",
                  "--ignore-submodules=none", "-z", head, merge, "--")
    if paths.intersection(map(os.fsdecode, changed.split(b"\0"))):
        raise ValueError("Replacement inputs changed in the test merge. Refresh the head.")


def commands(entry):
    targets = entry["modules"]
    build = ["lake", "build", "--wfail"]
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    return {
        "build": [*build, *("+" + m for m in targets)],
        "tests": [*build, *("+" + m for m in entry["tests"])],
        "client": [*lean, entry["client"]],
        "axioms": [*lean, "--run", AUDIT, *targets],
    }


def validate_audit(output, entry):
    used, _ = audit_records(output, entry)
    return used


def audit_records(output, entry):
    """Validate the complete transcript and retain every defining module and name."""
    rows = re.findall(r"(?m)^Module (\S+) \((\d+) declarations\)$", output)
    counts = [int(count) for _, count in rows]
    summaries = re.findall(r"(?m)^Checked (\d+) declarations \((\d+) private\) in (\d+) modules\. "
                           r"Axioms \[(.*)\]$", output)
    if len(summaries) != 1:
        raise ValueError("Expected one complete replacement audit.")
    total, private, size, axioms = summaries[0]
    used = set(axioms.split(", ")) if axioms else set()
    if (sorted(name for name, _ in rows) != sorted(entry["modules"]) or not all(counts)
            or int(size) != len(rows) or int(total) != sum(counts) or int(private) > int(total)
            or used - {"propext", "Classical.choice", "Quot.sound"}):
        raise ValueError("Incomplete or unsafe replacement audit.")
    lines = iter(output.splitlines())
    names = set()
    for module, count in rows:
        if next(lines, None) != f"Module {module} ({count} declarations)":
            raise ValueError("Unexpected replacement audit section.")
        for _ in range(int(count)):
            row = next(lines, "")
            if not row.startswith("  ") or not row.strip() or (module, row[2:]) in names:
                raise ValueError("Missing replacement audit declarations.")
            names.add((module, row[2:]))
    if not next(lines, "").startswith("Checked ") or next(lines, None) is not None:
        raise ValueError("Unexpected replacement audit output.")
    if (sum(n.startswith("_private.") for _, n in names) != int(private)
            or tuple(entry["probe"].split("::")) not in names or
            set(entry["declarations"].values()) - {name for _, name in names}):
        raise ValueError("Missing replacement audit target.")
    return used, names


def run(retired):
    """Unprivileged build job only. Never execute a submitted report or use a shell."""
    for package, entry in retired.items():
        print("Checking replacement for", package, flush=True)
        for field, argv in commands(entry).items():
            print("$", *argv, flush=True)
            if field != "axioms":
                subprocess.run(argv, check=True)
            else:
                # The workflow extracts this auditor from the trusted base.
                argv[argv.index(AUDIT)] = str(Path(__file__).with_name("RetirementAudit.lean"))
                output = subprocess.check_output(argv, text=True)
                print(output, end="")
                validate_audit(output, entry)
            print("Exit 0", flush=True)
