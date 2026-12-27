"""Reconcile complete Qin replay stdout with its inventory, including every source fallback."""

import argparse
from collections import Counter
from pathlib import Path
import re
import sys

if __package__:
    from .replay import LEAN_REVISION, PIN, ROOT, read_json, require
else:
    from replay import LEAN_REVISION, PIN, ROOT, read_json, require


def totals(label, rows):
    safe, thms, unsafe, partial = (sum(row[i] for row in rows) for i in range(4))
    return (f"{label}: {len(rows)} modules, {safe + unsafe + partial} entries, "
            f"{safe} safe, {thms} theorems, {unsafe} unsafe, {partial} partial.")


def entries(row):
    safe, _, unsafe, partial = row
    return safe + unsafe + partial


def inventory(lines, original, reference=None):
    """Bind output indices to module names. The old quiet run needs its own verbose reference."""
    marker = "source files against" if original else "sources and compiled headers,"
    matched, = [i for i, line in enumerate(lines)
                if line.startswith("Matched ") and marker in line]
    start = max(i for i, line in enumerate(lines[:matched]) if line.startswith("Lean (version "))
    require(f"commit {LEAN_REVISION}," in lines[start], "Unexpected Lean revision")
    if not original:
        require(lines[start - 1].startswith("Replay mode adapted, roots ["), "Missing adapted mode")
    rows, excluded = {}, set()
    pos = start + 1
    while lines[pos].startswith(("MODULE ", "Excluded ")):
        line = lines[pos]
        if line.startswith("MODULE "):
            _, index, name, s, t, u, p = line.split()
            require(int(index) == len(rows) + 1 and name not in rows and
                    name.startswith("DifferentialGeometry."), f"Unexpected module row {line}")
            rows[name] = tuple(map(int, (s, t, u, p)))
        else:
            require(line not in excluded, f"Duplicate exclusion {line}")
            excluded.add(line)
        pos += 1
    verbose = bool(rows)
    if not verbose:
        require(original and reference and not excluded, "Missing verbose module inventory")
        rows, excluded = reference
    counts = Counter(line.split(" / ")[0] for line in excluded)
    for name, (s, t, u, p) in rows.items():
        require(0 <= t <= s and counts.pop(f"Excluded unsafe {name}", 0) == u and
                counts.pop(f"Excluded partial {name}", 0) == p, f"Inconsistent inventory {name}")
    require(not counts, "Unknown exclusions")
    safe = sum(row[0] for row in rows.values())
    unique = re.fullmatch(r"Unique safe names (\d+)\. Identical duplicate theorem records (\d+)\.",
                          lines[pos])
    require(unique and sum(map(int, unique.groups())) == safe, "Safe declaration count mismatch")
    closure = re.fullmatch(rf"Checked {safe} roots, (\d+) transitive constants, axioms \[(.*)\]",
                           lines[pos + 1])
    require(closure and int(closure[1]) >= int(unique[1]) and
            set(closure[2].split(", ")) == {"propext", "Classical.choice", "Quot.sound"},
            "Missing complete Qin axiom audit")
    require(lines[pos + 2] == totals("Inventory", list(rows.values())), "Missing inventory totals")
    pos += 3
    if original:
        require(lines[pos] == f"Matched {len(rows)} source files against {PIN}.", "Wrong Qin pin")
    else:
        source_map = read_json(ROOT / "external/differential-geometry/SOURCE_MAP.json")
        require(source_map["revision"] == PIN, "Unexpected local source map")
        changed = 0
        for name in rows:
            old, new = source_map["files"][name.replace(".", "/") + ".lean"]
            require(lines[pos] == f"SOURCE {name} {old} {new}", f"Different source row {name}")
            changed += old != new
            pos += 1
        expected = f"Matched {len(rows)} sources and compiled headers, {changed} adaptations, "
        require(lines[pos] in (f"{expected}{basis} {PIN}." for basis in
                               ("pinned Git tree", "recorded upstream IDs")), "Wrong source summary")
    require(pos == matched, "Misplaced source summary")
    return rows, excluded, verbose, pos + 1


def verify(text, original=False, reference=None):
    """Check all checkpoints and timeout records in one unsegmented, full run."""
    lines = text.splitlines()
    rows, excluded, verbose, pos = inventory(lines, original, reference)
    direct, rebuilt, timeouts = [], [], []
    for i, (name, row) in enumerate(rows.items(), 1):
        if original:
            timeout = re.fullmatch(rf"Rechecking module {i} from source after uncaught exception: "
                                   r"while replaying declaration '(.+)':", lines[pos])
            if timeout:
                pos += 1
                require(lines[pos] == "(kernel) deterministic timeout", "Non-timeout fallback")
        else:
            timeout = re.fullmatch(rf"TIMEOUT {i} {re.escape(name)} (.+)", lines[pos])
        if timeout:
            require(lines[pos + 1] == f"MATCH {name} {entries(row)}", f"Missing comparison {name}")
            timeouts.append(("original" if original else "adapted", i, name, timeout[1], entries(row)))
            rebuilt.append(row)
            pos += 2
        else:
            if verbose or i % 50 == 0 or i == len(rows):
                require(lines[pos] == f"OK {i} {name}", f"Missing kernel checkpoint {i} {name}")
                pos += 1
            direct.append(row)
    if original:
        kernel, source = "Kernel replay", "Source compile and ConstantInfo comparison"
    else:
        kernel, source = "Direct kernel replay", "Independent recompilation and ConstantInfo comparison"
    end = f"Verified inclusive range 1..{len(rows)}" + ("." if original else f" of {len(rows)}.")
    require(lines[pos:pos + 3] == [totals(kernel, direct), totals(source, rebuilt), end],
            "Incomplete replay or incorrect method totals")
    require(sum(line.startswith(("Rechecking module ", "TIMEOUT ", "MATCH ")) for line in lines)
            == 2 * len(timeouts), "Extra fallback markers")
    return rows, excluded, timeouts


def review(adapted, original=None, reference=None):
    """Return per-method evidence for separate review. Each run has its own import order."""
    rows, excluded, timeouts = verify(adapted)
    if original is not None:
        ref = inventory(reference.splitlines(), True)[:2] if reference is not None else None
        old_rows, old_excluded, old_timeouts = verify(original, True, ref)
        require(rows == old_rows and excluded == old_excluded, "Different Qin inventories")
        timeouts = old_timeouts + timeouts
    return timeouts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--adapted", required=True, type=Path)
    parser.add_argument("--original", type=Path)
    parser.add_argument("--inventory", type=Path, help="verbose original audit for a quiet original log")
    args = parser.parse_args()
    if args.inventory and not args.original:
        parser.error("--inventory requires --original")
    try:
        results = review(args.adapted.read_text(), args.original and args.original.read_text(),
                         args.inventory and args.inventory.read_text())
        print("run", "index", "module", "timed_out_declaration", "matched_entries", sep="\t")
        for item in results:
            print(*item, sep="\t")
    except (IndexError, KeyError, ValueError, OSError) as error:
        sys.exit(f"Cannot verify Qin replay logs: {error}")
