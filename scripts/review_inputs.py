"""List statement inputs for diffing two trusted builds. This is never a verdict."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

if __package__:
    from . import acceptance
else:
    import acceptance

ROOT = acceptance.ROOT
sys.path.insert(0, str(ROOT / ".agents/skills/lean-orchestrator/scripts"))
import stmt_check


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def statement_rows(data, names):
    """Keep owner moves visible. Drop machine paths and traverse only in the Lean driver."""
    if (data.get("complete") is not True or not isinstance(data.get("consts"), dict)
            or not isinstance(data.get("theorems"), dict)):
        raise ValueError("Incomplete Lean inspection.")

    def check_node(name, item):
        if (not item.get("kind") or not item.get("type")
                or not isinstance(item.get("levels"), list) or not isinstance(item.get("refs"), list)
                or (item["kind"] in {"def", "opaque"} and not item.get("value"))):
            raise ValueError(f"Incomplete Lean declaration: {name}")
        # The driver replaces proof subterms with this sentinel and skips it in its walk.
        for ref in item["refs"]:
            if ref != "AUTO_PROOF" and ref not in data["consts"]:
                raise ValueError(f"Missing reference from {name}: {ref}")

    rows = []
    for name in sorted(set(names)):
        target = data["theorems"].get(name)
        if not target or target.get("kind") != "theorem" or not target.get("module"):
            raise ValueError(f"Expected a theorem. For a definition choose a theorem stating its law: {name}")
        check_node(name, target)
        rows.append(f"theorem {name} {target['module']} {digest(target)}")
    boundary = {}
    for name, item in sorted(data["consts"].items()):
        owner = item.get("module")
        if (item.get("missing") or not owner or not item.get("olean")
                or type(item.get("project")) is not bool):
            raise ValueError(f"Could not trace {name}.")
        if item["project"]:
            check_node(name, item)
            fields = {k: v for k, v in item.items() if k not in stmt_check.META_KEYS}
            rows.append(f"{item['kind']} {name} {owner} {digest(fields)}")
        elif owner.split(".")[0] == "LeanGeometry":
            raise ValueError(f"Local dependency resolved outside the main build: {name}")
        else:
            boundary[name] = owner
    rows.append(f"external names and modules only {digest(boundary)}")
    return rows


def inspect(module, names):
    acceptance.validate_declarations(names)
    if not re.fullmatch(r"LeanGeometry(?:\.[A-Za-z][A-Za-z0-9_]*)*", module):
        raise ValueError("Expected a LeanGeometry import.")
    head = acceptance.run("git", "rev-parse", "HEAD")
    acceptance.check_revision(head)
    pins = acceptance.run("git", "ls-tree", head, "--", "lean-toolchain", "lakefile.lean",
                          "lakefile.toml", "lake-manifest.json", "compat")
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        # The trusted-tree mode of LeanAFskills uses the pinned driver and a fresh process.
        side, _ = stmt_check.prepare(ROOT, None, None, None, scratch)
        stale = side.stale(["+" + module])
        if stale:
            raise ValueError(stale)
        error, data = side.dump(scratch, [], [module], names, side.project_dirs, False)
        if error or data is None:
            raise ValueError(error or "No Lean output.")
        rows = statement_rows(data, names)
    acceptance.check_revision(head)
    return [f"revision {head}", f"import {module}", f"driver {stmt_check.DRIVER_SHA256}",
            pins, *rows]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("module", help="one main-library import")
    cli.add_argument("theorems", nargs="+", help="fully qualified theorem names")
    args = cli.parse_args()
    try:
        print(*inspect(args.module, args.theorems), sep="\n")
    except (OSError, ValueError, stmt_check.ToolError) as err:
        cli.exit(1, f"{err}\n")
