#!/usr/bin/env python3
"""Check named Lake targets or the callers of a diff. Never issue mathematical acceptance."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__:
    from . import build_provenance, check_external, check_imports as ci, check_independent, research
else:
    import build_provenance, check_external, check_imports as ci, check_independent, research

STORE = Path(".lake/checks")
REGISTRY = Path("test/LeanGeometryTests.lean")
AUDIT = Path("test/independent/LibraryAxioms.lean")
PINS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "docs/upstreams.json")
BUILD = Path(".lake/build/lib/lean")


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], text=True)


def revision(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()


def changes(base):
    tracked = git("diff", "--no-renames", "--name-only", "-z", base, "--")
    new = git("ls-files", "--others", "--exclude-standard", "-z")
    return set((tracked + new).split("\0")) - {""}


def walk(graph, roots):
    # A single traversal no matter how many seeds share transitive imports.
    return ci.closure({**graph, "": set(roots)}, "") - {""}


def impact(library, tests, extra, graph, paths):
    """Exact changed roots, reverse closure and the production imports of that closure."""
    sources = library | tests | extra
    by_path = {p.as_posix(): name for name, p in sources.items()}
    changed = {by_path[p] for p in paths if p in by_path}
    # The test umbrella records registration. It would pull every unrelated test into a joint audit.
    changed.discard(ci.TEST)
    other = {p for p in paths if p.endswith(".lean") and p not in by_path}
    unsupported = {p for p in paths if p in PINS or p == str(AUDIT) or p.startswith("external/")
                   or (p in other and p.startswith(("LeanGeometry/", "test/", "examples/starter/")))}
    reached = walk(ci.reverse_imports(graph), changed) - {ci.TEST}
    required = walk(graph, reached)
    return dict(changed=sorted(changed), modules=sorted(reached & library.keys()),
                clients=sorted(reached & tests.keys()), independent=sorted(reached & extra.keys()),
                audit=sorted(required & library.keys()), outside=sorted(unsupported),
                other_lean=sorted(other - unsupported))


def scope(base):
    library = ci.sources(Path(ci.LIB))
    tests = ci.sources(Path("test") / ci.TEST)
    graph, extra = ci.checked_graph(library, tests, include_clients=True)
    return impact(library, tests, extra, graph, changes(base))


def identity(path):
    stat = path.stat()
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


def targeted(args):
    libs, clients = sorted(set(args.modules)), sorted(set(args.clients))
    if not clients and not args.build_only:
        raise ValueError("supply --clients or request --build-only")
    library = ci.sources(Path(ci.LIB))
    tests = ci.sources(Path("test") / ci.TEST) if clients else {}
    missing = (set(libs) - library.keys()) | (set(clients) - (tests.keys() - {ci.TEST}))
    if missing:
        raise ValueError(f"unknown targets {sorted(missing)}")
    local = library | tests
    # Capture cheap metadata before Lean reads headers. Compare only the
    # sources that determine this check, so independent edits can proceed.
    before = {p: identity(p) for p in local.values()}
    graph = ci.imports(local, roots=set(libs + clients))
    registered = ci.closure(graph, ci.TEST)
    unregistered = set(clients) - registered
    if unregistered:
        raise ValueError(f"unregistered tests {sorted(unregistered)}")
    if clients and not args.build_only:
        uncovered = set(libs) - walk(graph, clients)
        if uncovered:
            raise ValueError(f"named clients do not import {sorted(uncovered)}")
    reached = walk(graph, libs + clients)
    missing = sorted(m for m in reached - local.keys() if m.split(".")[0] in (ci.LIB, ci.TEST))
    if missing:
        raise ValueError(f"missing local imports {missing}")
    inputs = reached & local.keys()
    if clients:
        # A test can be registered through another test. Bind that path
        # without making unrelated registered clients part of the receipt.
        registration = {m: graph[m] & tests.keys() for m in registered & tests.keys()}
        inputs.update(walk(ci.reverse_imports(registration), clients))
    if any(identity(local[name]) != before[local[name]] for name in inputs):
        raise ValueError("named inputs changed during import discovery")
    sites = []
    for pointer in args.use:
        client, _, line = pointer.rpartition(":")
        if client not in clients or not line.isdecimal() or not 1 <= int(line) <= len(tests[client].read_text().splitlines()):
            raise ValueError(f"expected a named client and valid line number, got {pointer}")
        sites.append([str(tests[client]), int(line)])
    return dict(modules=libs, clients=clients, independent=[], audit=[] if args.build_only else libs, sites=sites,
                inputs=sorted(str(local[name]) for name in inputs))


def register(names, write):
    tests = ci.sources(Path("test") / ci.TEST)
    missing = set(names) - (tests.keys() - {ci.TEST})
    if missing:
        raise ValueError(f"unknown tests {sorted(missing)}")
    before = REGISTRY.read_bytes()
    registered = ci.closure(ci.imports(tests, roots={ci.TEST, *names}), ci.TEST)
    pending = sorted(set(names) - registered)
    for module in pending:
        print("import", module)
    if not write or not pending:
        return
    # Append only to a plain import list. Preserve the caller's grouping and edits.
    if any(line.strip() and line.strip() != "module" and not re.fullmatch(r"import\s+[\w.']+", line.strip())
           for line in before.decode().splitlines()):
        raise ValueError("review a nonstandard registry by hand")
    newline = b"\r\n" if b"\r\n" in before else b"\n"
    addition = b"" if before.endswith(b"\n") else newline
    addition += b"".join(b"import " + m.encode() + newline for m in pending)
    if REGISTRY.is_symlink():
        raise ValueError("register in the actual test root")
    with REGISTRY.open("r+b") as f:
        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if f.read() != before:
            raise ValueError("registry changed, retry")
        f.write(addition)


def key(item):
    ids = item.split("+")
    if len(ids) != len(set(ids)) or not all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", i) for i in ids):
        raise ValueError("expected distinct task IDs such as T12 or T3+T7")
    return "+".join(sorted(ids))


def save(path, record):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as tmp:
        json.dump(record, tmp, indent=2, sort_keys=True)
        tmp.write("\n")
    Path(tmp.name).replace(path)


@contextmanager
def attempt(item, mode):
    directory = STORE / key(item)
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        number = max((int(p.name.split("-")[1]) for p in directory.glob("attempt-[0-9]*")
                      if re.fullmatch(r"attempt-\d+", p.name)), default=0) + 1
        run = directory / f"attempt-{number}"
        run.mkdir()
        row = dict(attempt=number, item=directory.name, mode=mode, state="running",
                   started=datetime.now(timezone.utc).isoformat(timespec="seconds"), passed=[])
        save(run / "result.json", row)
        save(directory / "latest.json", {"attempt": number})
        try:
            yield run, row
        except BaseException as error:
            row["state"] = "incomplete"
            row["error"] = " ".join(str(error).split())[:480] or type(error).__name__
            raise
        else:
            row["state"] = "checked"
        finally:
            save(run / "result.json", row)


def source_digest(row):
    plan = row["scope"]
    paths = {Path(p) for p in PINS} | {AUDIT}
    if row["mode"] == "verify":
        # A new caller can enter a previously complete reverse closure.
        paths.update([Path("LeanGeometry.lean"), REGISTRY, Path("examples/starter/GeometryStarter.lean")])
        for root in ("LeanGeometry", "test/LeanGeometryTests", "test/independent"):
            paths.update(Path(root).rglob("*.lean"))
    else:
        paths.update(map(Path, plan["inputs"]))
        if plan["clients"]:
            paths.add(REGISTRY)  # Also cover older records without registry paths.
    return digest(paths)


def digest(paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(str(p).encode() + b"\0")
        h.update(build_provenance.sha(p).encode())
    return h.hexdigest()


def outputs(plan):
    for mod in sorted(set(plan["modules"] + plan["clients"] + plan["audit"])):
        stem = BUILD.joinpath(*mod.split("."))
        for suffix in (".olean", ".ilean", ".olean.private", ".olean.server"):
            path = stem.with_suffix(suffix)
            if suffix in (".olean", ".ilean") or path.exists():
                yield path


def checked(log, command):
    with log.open("w") as f:
        result = subprocess.run(command, stdout=f, stderr=subprocess.STDOUT, env=research.environment())
    text = log.read_text(errors="replace")
    error = next((s.strip() for s in text.splitlines()
                  if re.match(r"^\s*(?:.*?:\d+:\d+:\s*)?(error|warning)(?:\([^)]+\))?:", s)), "")
    if result.returncode or error:
        if not error:
            error = next((s.strip() for s in reversed(text.splitlines()) if s.strip()), "no diagnostic")
        raise ValueError(f"{log} exit {result.returncode}  {error[:300]}")
    return text


def replay(plan, run, lean, jobs):
    def client(path):
        file = Path(path)
        log = run / (path.replace("/", "-") + ".log")
        flags = ["-DautoImplicit=false"] if path == "examples/starter/GeometryStarter.lean" else []
        output = checked(log, [*lean, *flags, path])
        if file.name in check_independent.GAUSSIAN_TARGETS:
            check_independent.check_gaussian(file, output)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(client, plan["independent"]))


def check(args, item, base):
    with research.workspace(write=True), attempt(item, args.action) as (run, row):
        if Path(".lake/megalurbo.incomplete").exists():
            raise ValueError("Repair the interrupted research.py build before checking")
        print(run, flush=True)
        build = ["lake", "build", "--wfail"]
        lean = ["lake", "env", "lean", "-DwarningAsError=true"]
        row.update(head=revision("HEAD"), base=base, commands=dict(build=build, lean=lean))
        check_independent.check_compiler()
        if base:
            # Bind the discovery pass to the same source snapshot as the build.
            row["scope"] = {}
            before = source_digest(row)
            plan = scope(base)
            if plan["outside"] or not plan["audit"]:
                raise ValueError(f"no complete joint scope, review affected --base {base}")
        else:
            plan = targeted(args)
        row["scope"] = plan
        row["sources"] = source_digest(row)
        if base and before != row["sources"]:
            raise ValueError("sources changed during discovery")
        save(run / "result.json", row)
        targets = (plan["audit"] if base else plan["modules"]) + plan["clients"]
        checked(run / "build.log", [*build, *["+" + m for m in targets]])
        row["passed"].append("strict build")
        row["outputs"] = digest(outputs(plan))
        if base and plan["independent"]:
            replay(plan, run, lean, args.jobs)
            row["passed"].append("affected static clients")
        if plan["audit"]:
            output = checked(run / "audit.log", [*lean, "--run", str(AUDIT), "--external", *plan["audit"]])
            check_external.audit_inventory(plan["audit"], output)
            row["passed"].append("joint axiom audit" if base else "named axiom audit")
        if row["sources"] != source_digest(row) or row["outputs"] != digest(outputs(plan)):
            raise ValueError("inputs or outputs changed during checking")
        row["logs"] = digest(run.glob("*.log"))
    # The just-checked snapshot is already in memory. Only later readers
    # need to rehash it and inspect the latest attempt.
    summary(run, row)
    return 0


def summary(run, row, *, details=False):
    plan = row["scope"]
    mode = row["mode"] if plan["audit"] else "build-only"
    base = f"base={row['base'][:12]} " if row["base"] else ""
    print(f"{run} {mode} {base}start={row['head'][:12]} inputs={row['sources'][:12]}")
    print(f"checked {', '.join(row['passed'])} | modules={len(plan['modules'])} "
          f"clients={len(plan['clients'])} independent={len(plan['independent'])} "
          f"audit={len(plan['audit'])} | mathematical acceptance not assessed")
    for label in ("modules", "clients", "independent", "audit", "other_lean"):
        values = plan.get(label, [])
        if values and (details or label == "other_lean"):
            sample = values[:3] + (["…"] if len(values) > 3 else [])
            print("outside scope" if label == "other_lean" else label, len(values), *sample)
    if details:
        for source, line in plan.get("sites", []):
            print(f"client pointer {source}:{line}", Path(source).read_text().splitlines()[line-1].strip()[:240])


def status(item, *, details=False, covers=()):
    directory = STORE / key(item)
    latest = directory / "latest.json"
    if not latest.exists():
        print(item, "no record")
        return 1
    try:
        number = int(json.loads(latest.read_bytes())["attempt"])
        run = directory / f"attempt-{number}"
        record = run / "result.json"
        row = json.loads(record.read_bytes())
        if row["state"] == "running":
            # A killed attempt can leave a running record without a writer.
            with (directory / ".lock").open("rb") as lock:
                try:
                    fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
                except BlockingIOError:
                    print(run, "running", row["mode"], "no current pass")
                    return 1
                row = json.loads(record.read_bytes())
                if row["state"] == "running":
                    row["state"] = "interrupted"
        if row["item"] != directory.name or row["attempt"] != number:
            raise ValueError("wrong item or attempt")
        if row["state"] != "checked":
            print(run, row["state"], row["mode"], "no current pass", row.get("error", ""))
            return 1
        if (row["sources"] != source_digest(row) or row["outputs"] != digest(outputs(row["scope"]))
                or row["logs"] != digest(run.glob("*.log")) or json.loads(latest.read_bytes())["attempt"] != number):
            print(run, "stale inputs, artifacts, logs or attempt")
            return 1
        if covers:
            plan = row["scope"]
            if not plan["audit"]:
                print(run, "build-only, no audit")
                return 1
            # A large joint audit includes imports that were never explicit
            # targets. It supplies no caller evidence for those imports.
            targets = set(plan["modules"]).intersection(plan["audit"])
            missing = set(covers).difference(targets, plan["clients"], plan["independent"])
            if missing:
                print(run, "outside checked targets", *sorted(missing))
                return 1
            print("checked targets", *covers)
        summary(run, row, details=details)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
        print(item, "missing or invalid evidence, no current pass", str(error)[:240])
        return 1
    return 0


def main():
    if not Path("LeanGeometry.lean").is_file():
        raise ValueError("run from the LeanGeometry worktree root")
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    task = actions.add_parser("check", help="strict named build, clients and named axiom audit")
    task.add_argument("item")
    task.add_argument("modules", nargs="+")
    task.add_argument("--clients", nargs="+", default=[])
    task.add_argument("--use", action="append", default=[], metavar="CLIENT:LINE",
                      help="link a selected line of a named client in the handoff")
    task.add_argument("--build-only", action="store_true")
    task = actions.add_parser("status", help="read the latest results without invoking Lean")
    task.add_argument("items", nargs="+")
    task.add_argument("--details", action="store_true", help="include sample target names and requested client lines")
    task.add_argument("--covers", nargs="+", default=[], metavar="TARGET",
                      help="require exact audited module targets or client names/paths in one batch")
    task = actions.add_parser("register", help="preview missing test imports")
    task.add_argument("tests", nargs="+")
    task.add_argument("--write", action="store_true", help="append to the test root")
    task = actions.add_parser("affected", help="show current static callers, no build")
    task.add_argument("--base", required=True)
    task.add_argument("--json", action="store_true")
    task = actions.add_parser("verify", help="build and replay affected clients, jointly audit local imports")
    task.add_argument("--base", required=True)
    task.add_argument("--item", help="default verify-<base hash>")
    task.add_argument("--jobs", type=int, default=1, help="concurrent standalone clients only")
    args = parser.parse_args()
    if args.action == "status":
        if args.covers and len(args.items) != 1:
            parser.error("use status ITEM --covers TARGET ... for one batch")
        return max(status(item, details=args.details, covers=args.covers) for item in args.items)
    if args.action == "register":
        register(args.tests, args.write)
        return 0
    if args.action == "check":
        return check(args, args.item, None)
    base = revision(args.base)
    if args.action == "verify":
        if args.jobs < 1:
            parser.error("expected positive --jobs")
        return check(args, args.item or "verify-" + base[:12], base)
    plan = scope(base)
    if args.json:
        print(json.dumps(plan, sort_keys=True))
    else:
        print("Static candidates only. No checks run. Use --json for full scope.")
        for label, values in plan.items():
            print(label, len(values), *values[:3], "…" if len(values) > 3 else "")
    return int(bool(plan["outside"]))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"check_batch: {error}")
