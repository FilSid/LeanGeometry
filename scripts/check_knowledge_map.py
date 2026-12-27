"""Check the topic index against built Lean modules, one import at a time.

From the repository root, build the relevant modules first, then run
    lake env python3 scripts/check_knowledge_map.py [LeanGeometry.MODULE ...]

Omit the names to check the whole index. This checks visibility through
the documented import in the built environment. It cannot establish
that the type or proof matches a paper or that the import is minimal.
"""

import argparse
from pathlib import Path
import re
import subprocess
import sys


INDEX = Path("docs/knowledge-map.md")
HEADING = "## Topic and source index"
# Only interpolate dotted identifiers into the Lean probe.
NAME = r"[\w']+(?:\.[\w']+)*"
ROW = re.compile(
    rf"\|\s*\[({NAME})\]\(([^)]+)\)\s*\|\s*`({NAME})`\s*\|"
    r"(?:[^|\\]|\\.)+\|"  # A pipe inside the source column must be escaped.
)


def entries(text: str) -> dict[str, list[str]]:
    """Read only the local public import table. Reject unparsed rows."""
    lines = text.splitlines()
    if lines.count(HEADING) != 1:
        raise ValueError(f"Expected one {HEADING!r} in {INDEX}")
    start = lines.index(HEADING) + 1
    header = None
    groups: dict[str, list[str]] = {}
    for number, line in enumerate(lines[start:], start + 1):
        line = line.strip()
        if line.startswith("## "):
            break
        if header is None:
            if line.startswith("| Public import below "):
                header = number
            continue
        if number == header + 1:
            if not re.fullmatch(r"\|(?:\s*:?-{3,}:?\s*\|){3}", line):
                raise ValueError(f"{INDEX}:{number}: expected three column separators")
            continue
        if not line:
            continue
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"{INDEX}:{number}: invalid topic row")
        module, link, name = match.groups()
        path = Path("LeanGeometry", *module.split(".")).with_suffix(".lean")
        if link != f"../{path.as_posix()}" or not path.is_file():
            raise ValueError(f"{INDEX}:{number}: expected a link to {path}")
        groups.setdefault(module, []).append(name)
    if not groups:
        raise ValueError(f"No topic entries found in {INDEX}")
    return groups


def indexed_imports() -> dict[str, list[str]]:
    try:
        groups = entries(INDEX.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
    return {f"LeanGeometry.{module}": names for module, names in groups.items()}


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("modules", nargs="*", help="fully qualified public import in the index")
    selected = set(cli.parse_args().modules)
    groups = indexed_imports()
    if unknown := selected - groups.keys():
        cli.error("no index entry for " + ", ".join(sorted(unknown)))
    if selected:
        groups = {module: groups[module] for module in sorted(selected)}
    failed = False
    for module, names in groups.items():
        # Combining imports could hide a declaration missing from one of them.
        # Resolve a global declaration, not an expression using dot notation.
        source = f"module\nimport {module}\n" + "".join(
            f"#print sig {name if name.startswith('_root_.') else 'LeanGeometry.' + name}\n"
            for name in names
        )
        result = subprocess.run(
            ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
            input=source, text=True, capture_output=True,
        )
        if result.returncode:
            print(f"Failed with import {module}", file=sys.stderr)
            print(result.stdout + result.stderr, file=sys.stderr)
            failed = True
    if failed:
        raise SystemExit(1)
    count = sum(map(len, groups.values()))
    print(f"Checked {count} topic {'entry' if count == 1 else 'entries'} "
          f"through {len(groups)} built {'import' if len(groups) == 1 else 'imports'}.")


if __name__ == "__main__":
    main()
