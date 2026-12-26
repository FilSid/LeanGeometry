"""Check live upstream examples offline and optionally verify Lean's resolved references."""

import argparse
from functools import cache
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def references(root, source):
    # Lake strips the test library's srcDir from its module paths.
    path = source.relative_to("test") if source.parts[0] == "test" else source
    artifact = root / ".lake/build/lib/lean" / path.with_suffix(".ilean")
    data = json.loads(artifact.read_text(encoding="utf-8"))
    if data["module"] != ".".join(path.with_suffix("").parts):
        raise ValueError(f"{artifact}: wrong client module")
    resolved = {}
    for key, record in data["references"].items():
        constant = json.loads(key).get("c")
        if constant:
            resolved[constant["m"], constant["n"]] = record["usages"]
    return resolved


def at_use(usages, number, line, name):
    # Lean stores zero-based LSP positions with UTF-16 columns. Allow an
    # opened namespace or field notation such as .deriv for HasDerivAt.deriv.
    encoded = line.encode("utf-16-le")
    for row, start, end_row, end, *_ in usages:
        if row == end_row == number - 1 and 0 <= start < end <= len(encoded) // 2:
            spelling = encoded[start * 2:end * 2].decode("utf-16-le").removeprefix(".")
            if spelling == name or name.endswith("." + spelling):
                return True
    return False


def check(root=ROOT, *, built=False):
    index = json.loads((root / "docs/upstreams.json").read_text(encoding="utf-8"))
    required = set(index["project"]["phase_results"]["upstream_reuse"])
    seen = set()

    @cache
    def client(path):
        if (path.is_absolute() or ".." in path.parts or path.suffix != ".lean"
                or not (root / path).resolve().is_relative_to(root.resolve())):
            raise ValueError(f"Invalid sample file {path}")
        lines = (root / path).read_text(encoding="utf-8").splitlines()
        return lines, references(root, path) if built else {}

    # historical_endpoints belong to their original snapshots.
    for provider in index["adopted"]:
        for endpoint in provider.get("endpoints", []):
            name, module = endpoint["declaration"], endpoint["module"]
            if not module or not name or name in seen:
                raise ValueError(f"Missing provider or duplicate endpoint {name}")
            seen.add(name)
            sample = endpoint["sample"]
            path = Path(sample["file"])
            lines, resolved = client(path)
            application = sample["application"]
            leaf = re.escape(name.rsplit(".", 1)[-1])
            if (application.startswith(("--", "/-", "assert_no_sorry "))
                    or not re.search(rf"(?<![\w']){leaf}(?![\w'])", application)):
                raise ValueError(f"{path}: expected an application of {name}")
            checks = [(sample["line"], application)]
            if "assertion_line" in sample:
                checks.append((sample["assertion_line"], f"assert_no_sorry {name}"))
            for number, expected in checks:
                matches = [i for i, line in enumerate(lines, 1) if line.strip() == expected]
                if type(number) is not int or matches != [number]:
                    raise ValueError(f"{path}:{number}: expected a unique {name} use "
                                     f"matching {expected!r}, found lines {matches}")
                if built and not at_use(resolved.get((module, name), []), number, lines[number - 1], name):
                    raise ValueError(f"{path}:{number}: no Lean reference to {name} from {module}")
    if not seen or required - seen:
        raise ValueError(f"Missing active endpoints {sorted(required - seen)}")
    return len(seen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", action="store_true",
                        help="require .ilean references after building the corresponding clients")
    args = parser.parse_args()
    try:
        count = check(built=args.built)
    except (ValueError, OSError, KeyError, TypeError) as error:
        sys.exit(f"Upstream sample check failed: {error}")
    evidence = "source lines and Lean references" if args.built else "source lines"
    print(f"Checked {evidence} for {count} active upstream endpoints.")
