"""Compare actual module exports in two trusted, built LeanGeometry checkouts."""

import argparse
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from . import acceptance, check_imports, pr_certificate
else:
    import acceptance
    import check_imports
    import pr_certificate


DRIVER = Path(__file__).resolve().with_name("PublicInterface.lean")


def revision():
    if subprocess.check_output(["git", "status", "--porcelain", "-z", "--untracked-files=all"]):
        raise ValueError("Export from a clean checkout and keep snapshots outside it.")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def metadata():
    return {
        "revision": revision(),
        "driver": hashlib.sha256(DRIVER.read_bytes()).hexdigest(),
        "lean": subprocess.check_output(["lean", "--githash"], text=True).strip(),
        "inputs": {p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
                   for p in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")},
        "entries": sorted(check_imports.sources(Path("LeanGeometry"))),
    }


def check_modules(entries, graph):
    if (not entries or len(set(entries)) != len(entries)
            or set(entries) != {m for m in graph if acceptance.MODULE.fullmatch(m)}
            or any(dep not in graph for deps in graph.values() for dep in deps)):
        raise ValueError("Missing public import or stale main-library module.")


def export(path):
    if path.resolve().is_relative_to(Path.cwd()):
        raise ValueError("Keep snapshots outside the checkout.")
    if path.exists():
        raise ValueError(f"Choose a new snapshot path: {path}")
    head = metadata()
    # Native code keeps a full export practical. The compiler and runtime are
    # the checkout's own. The caller can point to the same script from both trees.
    with tempfile.TemporaryDirectory() as scratch:
        binary = Path(scratch) / "public-interface"
        cfile = binary.with_suffix(".c")
        subprocess.run(["lean", "-R", DRIVER.parent, "-DwarningAsError=true",
                        "-c", cfile, DRIVER], check=True)
        subprocess.run(["leanc", "-O2", "-o", binary, cfile], check=True)
        raw = binary.with_suffix(".jsonl")
        with raw.open("wb") as out:
            subprocess.run(["lake", "--no-build", "env", binary, *head["entries"]],
                           check=True, stdout=out)
        if metadata() != head:
            raise ValueError("Checkout changed during interface export.")
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            saved = Path(temp) / "snapshot"
            with raw.open("rb") as stream, gzip.open(saved, "wb", compresslevel=1) as out:
                out.write((json.dumps(head, sort_keys=True) + "\n").encode())
                seen = {}
                total = 0
                for line in stream:
                    row = json.loads(line)
                    if isinstance(row, dict):
                        if (row != {"modules": len(seen), "declarations": total}
                                or not total or stream.read(1)):
                            raise ValueError("Incomplete Lean export.")
                        check_modules(head["entries"], seen)
                        out.write(line)
                        break
                    module, imports, _, decls = row
                    if module in seen:
                        raise ValueError(f"Duplicate module {module}.")
                    seen[module] = imports
                    total += len(decls)
                    out.write(line)
                else:
                    raise ValueError("Missing Lean export totals.")
            path.hardlink_to(saved)
    print(f"{head['revision']}  {len(head['entries'])} entries, {len(seen)} modules, "
          f"{total} exported declaration records")


# A snapshot stores the full structural types without repeating shared subterms.
# Digest children first so unrelated changes to DAG indices do not affect a type.
CHILDREN = {"app": 2, "forall": 2, "lam": 2, "let": 3, "proj": 1,
            "bvar": 0, "sort": 0, "const": 0, "nat": 0, "str": 0}


def types(table):
    digests = []
    for tag, *fields in table:
        arity = CHILDREN[tag]
        refs = fields[:arity]
        if len(refs) != arity or any(type(i) is not int or i < 0 for i in refs):
            raise ValueError("Malformed type expression.")
        h = hashlib.sha256(repr((tag, fields[arity:])).encode())
        for i in refs:
            h.update(digests[i])
        digests.append(h.digest())
    return digests


def read_snapshot(path):
    graph, names = {}, {}
    count = 0
    with gzip.open(path, "rb") as stream:
        head = json.loads(stream.readline())
        for line in stream:
            row = json.loads(line)
            if isinstance(row, dict):
                if (row != {"modules": len(graph), "declarations": count}
                        or stream.read(1) or not count):
                    raise ValueError("Wrong snapshot totals or trailing content.")
                break
            module, imports, table, declarations = row
            if module in graph:
                raise ValueError(f"Duplicate module {module}.")
            graph[module] = imports
            signatures = types(table)
            for name, kind, levels, idx, axioms in declarations:
                by_module = names.setdefault(name, {})
                if module in by_module or type(idx) is not int or idx < 0:
                    raise ValueError(f"Invalid or duplicate {module} declaration {name}.")
                digest = hashlib.sha256(repr((kind, levels)).encode() + signatures[idx]).hexdigest()
                by_module[module] = (digest, tuple(sorted(axioms)))
                count += 1
        else:
            raise ValueError("Missing snapshot totals.")
    check_modules(head["entries"], graph)
    return head, graph, names


def visible(snapshot, bits):
    """Reconstruct each entry independently using the compiled public import graph."""
    head, graph, names = snapshot
    order = list(TopologicalSorter(graph).static_order())
    exposure = dict.fromkeys(graph, 0)
    for entry in head["entries"]:
        exposure[entry] = bits[entry]
    for module in reversed(order):
        if not exposure[module]:
            raise ValueError(f"Unreachable module {module}.")
        for dep in graph[module]:
            exposure[dep] |= exposure[module]

    # Lean permits some identical generated declarations in several modules.
    # getModuleIdxFor? uses the first provider in dependency-first import order.
    competing = {}
    for name, rows in names.items():
        if len(rows) > 1:
            for module in rows:
                competing.setdefault(module, []).append(name)
    owners, selected = {}, {}
    for module in order:
        providers = {}
        for dep in reversed(graph[module]):
            providers.update(owners[dep])
        for name in competing.get(module, []):
            providers.setdefault(name, module)
        owners[module] = providers
        if module in bits:
            for name, provider in providers.items():
                pair = (name, provider)
                selected[pair] = selected.get(pair, 0) | bits[module]
    result = {}
    for name, rows in names.items():
        found = {}
        for module, record in rows.items():
            mask = exposure[module] if len(rows) == 1 else selected.get((name, module), 0)
            if mask:
                found[module] = (mask, *record)
        result[name] = found
    return result


def coverage(claims, reviews, after, bits):
    pr_certificate.validate_claims(claims)
    if len(set(claims)) != len(claims):
        raise ValueError("Duplicate expected claim.")
    claimed = {}
    for claim in claims:
        entry, sep, name = claim.rpartition("::")
        if sep:
            mask = bits.get(entry, 0)
            if not any(mask & row[0] for owner, row in after.get(name, {}).items()
                       if not acceptance.MODULE.fullmatch(owner)):
                raise ValueError(f"No such upstream reuse: {claim}")
        else:
            mask = sum(row[0] for owner, row in after.get(name, {}).items()
                       if acceptance.MODULE.fullmatch(owner))
            if not mask:
                raise ValueError(f"No exported local target: {claim}")
        claimed.setdefault(name, {})[claim] = mask

    certified = {}
    for review in reviews:
        if "owners" not in review:
            raise ValueError("Supply only main-library certificates for interface comparison.")
        for name, owner in review["owners"].items():
            row = after.get(name, {}).get(owner)
            if not row or not row[0] & bits.get(review["module"], 0):
                raise ValueError(f"Certificate entry or provider differs for {name}.")
            if tuple(sorted(review["axioms"][name])) != row[2]:
                raise ValueError(f"Certificate axioms differ for {name}.")
        # Local PR claims use a plain name, but a client only tests its own import.
        for claim in pr_certificate.claim_keys(review):
            certified[claim] = certified.get(claim, 0) | bits[review["module"]]
    return claimed, certified


def explanations(plan, old, new, before, after):
    if plan is None:
        return {}, set(), {}
    if plan["base"] != old["revision"] or plan["candidate"] != new["revision"]:
        raise ValueError("Stale interface decisions.")
    renames = plan.get("renames", {})
    if len(set(renames.values())) != len(renames) or any(
            src not in before or src in after or dst not in after or dst in before
            for src, dst in renames.items()):
        raise ValueError("Renames must map distinct removed names to distinct additions.")
    explained = set()
    for group in plan.get("groups", []):
        if not group["reason"].strip() or not group["names"]:
            raise ValueError("Give specific names and a reason for each group.")
        for name in group["names"]:
            if name in explained:
                raise ValueError(f"Duplicate explanation for {name}.")
            explained.add(name)
    retired = plan.get("retired", {})
    if (retired.keys() - (set(old["entries"]) - set(new["entries"]))
            or any(not reason.strip() for reason in retired.values())):
        raise ValueError("Only removed imports can be explained as retired.")
    return renames, explained, retired


def compare(base, candidate, claims=(), reviews=(), plan=None):
    old, new = base[0], candidate[0]
    if old["driver"] != new["driver"] or old["lean"] != new["lean"]:
        raise ValueError("Use the same exporter and Lean revision for both snapshots.")
    entries = sorted(set(old["entries"]) | set(new["entries"]))
    bits = {entry: 1 << i for i, entry in enumerate(entries)}
    before, after = visible(base, bits), visible(candidate, bits)
    claimed, certified = coverage(claims, reviews, after, bits)
    renames, explained, retired = explanations(plan, old, new, before, after)
    mapped = {dst: src for src, dst in renames.items()}
    changes, gaps, sets = {}, {}, {}
    changed_claims = set()

    def group(mask):
        if mask not in sets:
            sets[mask] = str(len(sets))
        return sets[mask]

    def describe(rows):
        return {owner: dict(entries=group(mask), type_sha256=ty, axioms=used)
                for owner, (mask, ty, used) in rows.items()}

    for name in sorted((before.keys() | after.keys()) - renames.keys()):
        src = mapped.get(name, name)
        left, right = before.get(src, {}), after.get(name, {})
        if src == name and left == right:
            continue
        a = sum(row[0] for row in left.values())
        b = sum(row[0] for row in right.values())
        kinds = set()
        affected = b & ~a
        if src != name:
            kinds.add("renamed")
            affected = b
        if not left:
            kinds.add("added")
        elif not right:
            kinds.add("removed")
        elif a != b:
            kinds.add("visibility")
        for p, (pm, pt, pa) in left.items():
            for q, (qm, qt, qa) in right.items():
                shared = pm & qm
                if not shared and (len(left) > 1 or len(right) > 1):
                    continue
                for field, x, y in (("provider", p, q), ("type", pt, qt), ("axioms", pa, qa)):
                    if x != y:
                        kinds.add(field)
                        affected |= shared
        changes[name] = dict(previous_name=src, kinds=sorted(kinds),
                             before=describe(left), after=describe(right))
        lost = a & ~b
        unclaimed, uncertified = affected, 0
        for claim, scope in claimed.get(name, {}).items():
            unclaimed &= ~scope
            uncertified |= affected & scope & ~certified.get(claim, 0)
            if affected & scope & certified.get(claim, scope):
                changed_claims.add(claim)
        if unclaimed or uncertified or lost or src != name:
            gaps[name] = dict(unclaimed=group(unclaimed), uncertified=group(uncertified),
                              lost=group(lost), renamed=src != name)

    if explained - gaps.keys():
        raise ValueError("Explanation without a corresponding gap or rename.")
    unknown = sorted(gaps.keys() - explained)
    dropped = sorted(set(old["entries"]) - set(new["entries"]) - retired.keys())
    missing = sorted(set(claims) - certified.keys())
    extra = sorted(certified.keys() - set(claims))
    certificate_entries = {key: group(mask) for key, mask in sorted(certified.items())}
    return dict(base=old["revision"], candidate=new["revision"], lean=old["lean"],
                inputs_before=old["inputs"], inputs_after=new["inputs"],
                added_entries=sorted(set(new["entries"]) - set(old["entries"])),
                unexplained_retirements=dropped, changes=changes,
                entry_sets={key: [m for m in entries if bits[m] & mask] for mask, key in sets.items()},
                claims=sorted(claims), certificates=sorted(certified), gaps=gaps,
                certificate_entries=certificate_entries,
                claims_without_interface_changes=sorted(set(claims) - changed_claims),
                missing_certificates=missing, unclaimed_certificates=extra,
                decisions=plan, unexplained=unknown, complete=not (unknown or dropped or missing or extra))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    save = actions.add_parser("export")
    save.add_argument("output", type=Path)
    diff = actions.add_parser("compare")
    diff.add_argument("base", type=Path)
    diff.add_argument("candidate", type=Path)
    diff.add_argument("--expect", action="append", default=[])
    diff.add_argument("--report", type=Path, action="append", default=[])
    diff.add_argument("--decisions", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "export":
            export(args.output)
            return
        before, after = read_snapshot(args.base), read_snapshot(args.candidate)
        reports = [p.read_text(encoding="utf-8").strip() for p in args.report]
        reviews = pr_certificate.check_coverage(set(), [], reports, after[0]["revision"])
        plan = json.loads(args.decisions.read_bytes()) if args.decisions else None
        result = compare(before, after, args.expect, reviews, plan)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        if not result["complete"]:
            parser.exit(1, "Unexplained interface or evidence differences. Review the JSON report.\n")
    except (OSError, EOFError, ValueError, KeyError, TypeError, IndexError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Interface check failed: {exc}\n")


if __name__ == "__main__":
    main()
