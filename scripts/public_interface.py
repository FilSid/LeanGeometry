"""Compare actual module exports in two trusted, built LeanGeometry checkouts."""

import argparse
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
                seen = set()
                total = 0
                for line in stream:
                    row = json.loads(line)
                    if isinstance(row, dict):
                        if (row != {"modules": len(seen), "declarations": total}
                                or not total or not seen.issuperset(head["entries"]) or stream.read(1)):
                            raise ValueError("Incomplete Lean export.")
                        out.write(line)
                        break
                    module, _, _, decls = row
                    if module in seen:
                        raise ValueError(f"Duplicate module {module}.")
                    seen.add(module)
                    total += len(decls)
                    out.write(line)
                else:
                    raise ValueError("Missing Lean export totals.")
            path.hardlink_to(saved)
    print(f"{head['revision']}  {len(head['entries'])} entries, {len(seen)} modules, "
          f"{total} exported declaration records")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    save = actions.add_parser("export")
    save.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        export(args.output)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
