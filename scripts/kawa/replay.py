#!/usr/bin/env python3
"""Replay a project's compiled closure or its original or adapted Qin dependencies."""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
QIN = "DifferentialGeometry"
PIN = "260d78bde1734eea2c25ed8b015c254d680f481f"
LEAN_REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
REPLAY_SHA256 = "251ed00e1cedd95c5d1fc4104ac191beb1de618abbc2fc49319ff0e37d139329"
STRICT = ["-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false"]
MODULE = re.compile(r"[A-Za-z_][\w']*(?:\.[\w']+)*")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(command, **kwargs):
    return sp.check_output(command, text=True, **kwargs)


def make_driver(lean, dest):
    """Alter only the namespace, entry point and per-declaration heartbeat budget."""
    require(run([lean, "--githash"]).strip() == LEAN_REVISION, "Expected the pinned Lean 4.36.0")
    print(run([lean, "--version"]).strip(), flush=True)
    prefix = Path(run([lean, "--print-prefix"]).strip())
    replay = (prefix / "src/lean/Lean/Replay.lean").read_bytes()
    require(hashlib.sha256(replay).hexdigest() == REPLAY_SHA256, "Unexpected Lean replay source")
    installed = replay.decode()
    start = installed.index("namespace Lean.Kernel.Environment\n")
    stop = installed.index("\nend Kernel.Environment\n", start)
    kernel = installed[start:stop] + "\nend Lean.Kernel.Environment\n"
    for old, new in [
        ("namespace Replay\n", "namespace ReplayProbe\n"),
        ("end Replay\n", "end ReplayProbe\n"),
        ("open Replay\n", "open ReplayProbe\n"),
        ("public def replay (", "def boundedReplay ("),
        ("addDeclCore 0 0 d", "addDeclCore 35000000 0 d"),
    ]:
        require(kernel.count(old) == 1, "Unexpected Lean replay source near " + old)
        kernel = kernel.replace(old, new)
    template = (HERE / "Driver.lean.in").read_text()
    dest.write_text(template.replace("/- BOUNDED REPLAY -/", kernel))


@dataclass(frozen=True)
class Module:
    name: str
    safe: int
    theorems: int
    unsafe: int
    partial: int
    obj: Path
    header: dict

    @property
    def entries(self):
        return self.safe + self.unsafe + self.partial

    @property
    def path(self):
        return Path(self.name.replace(".", "/")).with_suffix(".lean")


def describe(label, rows):
    print(f"{label}: {len(rows)} modules, {sum(m.entries for m in rows)} entries, "
          f"{sum(m.safe for m in rows)} safe, {sum(m.theorems for m in rows)} theorems, "
          f"{sum(m.unsafe for m in rows)} unsafe, {sum(m.partial for m in rows)} partial.",
          flush=True)


def check_closure(output, modules):
    roots = sum(row.safe for row in modules)
    require(re.fullmatch(rf"Checked {roots} roots, \d+ transitive constants, axioms \[.*\]", output),
            "Missing complete axiom check")


def inventory(command, roots, project, audit, objects, verbose):
    prefixes = {m.split(".")[0] for m in roots} if project else {QIN}
    args = ["inventory", "audit" if audit else "list", ",".join(sorted(prefixes)), *roots]
    modules, names = [], set()
    lines = run(command + args).splitlines()
    summary = lines[-2] if audit else lines[-1]
    for line in lines[:-2 if audit else -1]:
        if line.startswith("MODULE "):
            _, index, name, s, t, u, p, details = line.split(maxsplit=7)
            require(int(index) == len(modules) + 1 and MODULE.fullmatch(name) and name not in names
                    and name.split(".")[0] in prefixes, f"Unexpected module {index} {name}")
            obj, header = json.loads(details)
            row = Module(name, int(s), int(t), int(u), int(p), Path(obj), header)
            if objects:
                expected = objects / row.path.with_suffix(".olean")
                require(expected.is_file() and row.obj.samefile(expected),
                        f"Wrong provider for {name}, expected {expected}, found {obj}")
            modules.append(row)
            names.add(name)
            if verbose:
                print(f"MODULE {index} {name} {s} {t} {u} {p}")
        else:
            require(line.startswith(("Excluded unsafe ", "Excluded partial ")), line)
            print(line)
    require(modules and (not project or names.issuperset(roots)), "Missing requested modules")
    counts = re.fullmatch(r"Unique safe names (\d+)\. Identical duplicate theorem records (\d+)\.",
                          summary)
    require(counts and sum(map(int, counts.groups())) == sum(m.safe for m in modules),
            "Incomplete declaration inventory")
    print(summary)
    if audit:
        check_closure(lines[-1], modules)
        print(lines[-1])
    describe("Inventory", modules)
    return modules


def original_blobs(git):
    raw = sp.check_output(["git", "--no-replace-objects", "-C", git, "ls-tree",
                           "-rz", "--full-tree", PIN, "--", QIN])
    blobs = {}
    for entry in raw.split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            mode, kind, oid = meta.split()
            require(mode in (b"100644", b"100755") and kind == b"blob",
                    f"Unexpected source object {path}")
            blobs[path.decode()] = oid.decode()
    return blobs


def unique_fields(pairs):
    fields = {}
    for key, value in pairs:
        require(key not in fields, f"Duplicate source map key {key}")
        fields[key] = value
    return fields


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_fields)


def check_sources(lean, qin, git, adapted, modules, verbose):
    """Check the selected files and compare source imports to the actual compiled DAG."""
    if adapted:
        index = read_json(ROOT / "docs/upstreams.json")["vendored"]["differential-geometry"]
        source_map = read_json(ROOT / "external/differential-geometry/SOURCE_MAP.json")
        require(index["revision"] == source_map["revision"] == PIN, "Unexpected Qin pin")
        maintained = set(index["maintained"])
    upstream = original_blobs(git) if git else None
    require(adapted or upstream, "Original Qin requires the pinned Git tree")
    changed, paths = 0, []
    for row in modules:
        rel = str(row.path)
        source = qin / rel
        require(not source.is_symlink() and source.is_file(), f"Invalid source {source}")
        contents = source.read_bytes()
        oid = hashlib.sha1(f"blob {len(contents)}\0".encode() + contents).hexdigest()
        original = oid
        if adapted:
            original, local = source_map["files"][rel]
            require(row.name in maintained and original and re.fullmatch("[a-f0-9]{40}", original)
                    and local == oid, f"Unexpected adapted Qin source {rel}")
        if upstream is not None:
            require(upstream.get(rel) == original, f"Git mismatch {rel}")
        changed += original != oid
        if verbose or original != oid:
            print(f"SOURCE {row.name} {original} {oid}")
        require("\n" not in rel and "\r" not in rel, "Invalid path for Lean header parser")
        paths.append(rel + "\n")
    output = run([lean, "--deps-json", "--stdin"], cwd=qin, input="".join(paths))
    for row, parsed in zip(modules, json.loads(output)["imports"], strict=True):
        require(not parsed["errors"] and parsed["result"] == row.header,
                f"Source and compiled headers differ in {row.name}: {parsed['errors']}")
    basis = "pinned Git tree" if upstream is not None else "recorded upstream IDs"
    print(f"Matched {len(paths)} sources and compiled headers, {changed} adaptations, "
          f"{basis} {PIN}.", flush=True)


def source_check(lean, command, qin, tmp, row):
    obj = (tmp / row.path).with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    sp.run([lean, *STRICT, "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true",
            "-o", obj, row.path], cwd=qin, check=True)
    result = run(command + ["compare", row.name, obj]).strip()
    require(result == f"MATCH {row.name} {row.entries}", "Source comparison failed " + row.name)
    print(result, flush=True)


def read_progress(stream, modules, i, hi, verbose):
    """Require an ordered CHECK/OK pair for each module accepted by the kernel."""
    errors, checking = [], False
    for line in stream:
        line = line.rstrip("\n")
        if line.startswith(("CHECK ", "OK ")):
            state, number, name = line.split()
            require(i <= hi and int(number) == i and name == modules[i - 1].name
                    and checking == (state == "OK"), f"Unexpected replay marker {line}")
            checking = not checking
            if not checking:
                if verbose or i % 50 == 0 or i == hi:
                    print(line, flush=True)
                i += 1
        else:
            errors.append(line)
    return i, checking, "\n".join(errors)


def replay(lean, command, qin, tmp, modules, lo, hi, verbose):
    project = qin is None
    passed, rebuilt = [], []
    i = lo
    while i <= hi:
        args = ["replay", "project" if project else "external", str(i)]
        args.extend(m.name for m in modules[i - 1:hi])
        with sp.Popen(command + args, stdout=sp.PIPE, stderr=sp.STDOUT, text=True) as proc:
            start = i
            i, checking, output = read_progress(proc.stdout, modules, i, hi, verbose)
            status = proc.wait()
        passed.extend(modules[start - 1:i - 1])
        if status == 0:
            require(i == hi + 1 and not checking, "Incomplete replay")
            if project:
                check_closure(output, modules)
                print(output)
            else:
                require(not output, output)
            break
        timeout = re.fullmatch(r"uncaught exception: while replaying declaration '([^\n]+)':\n"
                               r"\(kernel\) deterministic timeout", output)
        require(not project and status == 1 and checking and timeout, output or f"Exit {status}")
        row = modules[i - 1]
        print(f"TIMEOUT {i} {row.name} {timeout[1]}", flush=True)
        source_check(lean, command, qin, tmp, row)
        rebuilt.append(row)
        i += 1
    require(len(passed) + len(rebuilt) == hi - lo + 1, "Gap in verification")
    describe("Direct kernel replay", passed)
    describe("Independent recompilation and ConstantInfo comparison", rebuilt)
    print(f"Verified inclusive range {lo}..{hi} of {len(modules)}.")
    if rebuilt:
        print(f"Review each of the {len(rebuilt)} TIMEOUT and MATCH pairs separately.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["project", "original", "adapted"])
    parser.add_argument("roots", nargs="*", help="compiled entry modules")
    parser.add_argument("--roots-file", type=Path, help="additional module names, one per line")
    parser.add_argument("--qin", type=Path, help="Qin sources (required for original)")
    parser.add_argument("--objects", type=Path, help="expected Lean library directory")
    parser.add_argument("--git-tree", type=Path, help="Git repository containing the pinned Qin commit")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--start", type=int, default=1, help="first external module (inclusive)")
    parser.add_argument("--end", type=int, help="last external module (inclusive)")
    parser.add_argument("--verbose", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--audit-only", action="store_true")
    group.add_argument("--replay-only", action="store_true")
    group.add_argument("--source-only", type=int, metavar="INDEX")
    group.add_argument("--inventory-only", action="store_true")
    args = parser.parse_intermixed_args()
    roots = args.roots
    if args.roots_file:
        roots.extend(args.roots_file.read_text().splitlines())
    require(roots and len(roots) == len(set(roots)) and all(MODULE.fullmatch(m) for m in roots),
            "Supply nonempty, distinct Lean module names")
    project = args.mode == "project"
    partial = args.start != 1 or args.end is not None
    if project:
        require(not (args.qin or args.git_tree or partial or args.source_only is not None),
                "Project mode replays the entire local closure without Qin options")
    if args.mode == "original":
        require(args.qin, "Specify --qin with the upstream source directory")
        args.git_tree = args.git_tree or args.qin
    if partial:
        require(not (args.audit_only or args.inventory_only or args.source_only is not None),
                "Intervals are for external replay only")
    qin = None if project else (args.qin or ROOT / "external/differential-geometry").resolve()
    objects = args.objects or (qin / ".lake/build/lib/lean" if qin else None)
    lean = shutil.which(args.lean)
    require(lean, "Cannot locate Lean")
    lean = os.path.abspath(lean)
    os.environ["LEAN_NUM_THREADS"] = "1"
    path = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    require(any(path), "Set LEAN_PATH from the matching build environment")
    os.environ["LEAN_PATH"] = os.pathsep.join(str(Path(p).resolve()) for p in path if p)
    print(f"Replay mode {args.mode}, roots {roots}", flush=True)
    with tempfile.TemporaryDirectory(prefix="kawa-replay-") as directory:
        tmp = Path(directory)
        driver = tmp / "Driver.lean"
        make_driver(lean, driver)
        command = [lean, *STRICT, "--run", driver]
        audit = args.audit_only or (not project and not args.replay_only
                                    and args.source_only is None and not args.inventory_only)
        modules = inventory(command, roots, project, audit, objects, args.verbose)
        if qin:
            check_sources(lean, qin, args.git_tree, args.mode == "adapted", modules, args.verbose)
        if args.source_only is not None:
            require(1 <= args.source_only <= len(modules), "Invalid module index")
            source_check(lean, command, qin, tmp, modules[args.source_only - 1])
        elif not args.audit_only and not args.inventory_only:
            end = len(modules) if args.end is None else args.end
            require(1 <= args.start <= end <= len(modules), "Invalid inclusive replay range")
            replay(lean, command, qin, tmp, modules, args.start, end, args.verbose)


if __name__ == "__main__":
    try:
        main()
    except sp.CalledProcessError as error:
        sys.exit(error.output or str(error))
    except (OSError, KeyError, ValueError) as error:
        sys.exit(f"Replay failed: {error}")
