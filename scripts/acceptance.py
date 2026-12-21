"""Produce a revision-specific main-library acceptance report from an independent review."""

import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
from textwrap import indent

ROOT = Path(__file__).resolve().parents[1]
FIELDS = ("revision", "claim", "source", "author", "reviewer", "comparison", "verdict", "module")
CHECKS = (
    ("python3", "scripts/check_dependency_lock.py"),
    ("python3", "scripts/check_imports.py"),
    ("lake", "build", "--wfail"),
    ("lake", "test", "--wfail"),
    ("lake", "env", "lean", "-DwarningAsError=true", "--run", "test/independent/LibraryAxioms.lean"),
)

# Keep the reader and the issuer on the same Markdown format.
REVIEW_FIELDS = ("claim", "source", "author", "reviewer", "verdict", "comparison")
HEADER = """# LeanGeometry formalization certificate

**READY FOR FORMAL ACCEPTANCE** at `{revision}` for the following main-library claim only.

## Independent fidelity review"""
CLIENT_HEADING = "Public client with `assert_no_sorry`, signatures and transitive axioms"
LIMITS = """The reviewer supplied the mathematical judgment. This unsigned record covers
the stated claim only. Other packages, parent claims and merge decisions
require separate evidence."""


def run(*args, source=None):
    print("Checking", shlex.join(args), file=sys.stderr, flush=True)
    proc = subprocess.run(args, cwd=ROOT, input=source, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        raise ValueError(f"Failed command `{shlex.join(args)}`")
    return proc.stdout.strip()


def check_revision(revision):
    if run("git", "rev-parse", "HEAD") != revision:
        raise ValueError("The independent review must cover the current commit.")
    if run("git", "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("The working tree differs from the reviewed commit.")


def validate(review):
    if not isinstance(review, dict):
        raise ValueError("Expected one independent review.")
    for key in FIELDS:
        value = review.get(key)
        if (not isinstance(value, str) or not value or value != value.strip()
                or re.fullmatch(r"<[^<>]+>", value)
                or (key != "verdict" and value.casefold() in {"pending", "todo", "tbd", "n/a"})):
            raise ValueError(f"Missing or malformed review field `{key}`.")
    if review["verdict"] != "pass":
        raise ValueError("Independent review has not passed.")
    if review["author"].casefold() == review["reviewer"].casefold():
        raise ValueError("The author cannot issue the independent verdict.")
    module = review["module"]
    if not re.fullmatch(r"LeanGeometry(?:\.[A-Za-z][A-Za-z0-9_]*)*", module):
        raise ValueError("Expected a main-library module.")
    if not ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file():
        raise ValueError("The reviewed import has no current library source.")
    names = review.get("declarations")
    if not isinstance(names, list) or not names or not all(
        isinstance(n, str) and re.fullmatch(r"LeanGeometry(?:\.[^\W\d][\w']*)+", n) for n in names
    ):
        raise ValueError("Expected fully qualified LeanGeometry declarations.")


def public_client(module, names):
    probe = f"module\nimport {module}\nimport Mathlib.Util.AssertNoSorry\n"
    for name in names:
        probe += f"#print sig {name}\nassert_no_sorry {name}\n#print axioms {name}\n"
    return probe


def certificate(review):
    validate(review)
    rev = review["revision"]
    check_revision(rev)
    probe = public_client(review["module"], review["declarations"])
    for command in CHECKS[:-1]:
        print(run(*command), file=sys.stderr)
    audit = run(*CHECKS[-1])
    print(audit, file=sys.stderr)
    client = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 "--stdin", source=probe)
    check_revision(rev)
    evidence = "\n".join(f"- `{shlex.join(c)}`" for c in CHECKS)
    summary = "\n".join(indent(f"{k.title():12}{review[k]}", "    ") for k in REVIEW_FIELDS)
    return f"""{HEADER.format(revision=rev)}

{summary}

## Passed checks

{evidence}

{audit}

{CLIENT_HEADING}

```lean
{probe.rstrip()}
```

```text
{client}
```

{LIMITS}
"""


def main(args):
    review = None
    try:
        if len(args) != 1:
            raise ValueError("Supply one file with the independent review.")
        review = json.loads(Path(args[0]).read_text(encoding="utf-8"))
        report = certificate(review)
    except (OSError, ValueError) as error:
        print("# LeanGeometry formalization report\n\n**NOT READY**\n")
        print(error)
        if isinstance(review, dict):
            for key in ("claim", "revision", "comparison"):
                if isinstance(review.get(key), str):
                    print(indent(f"{key.title():12}{review[key]}", "    "))
        print("\nResolve the missing evidence or failed check before reissuing.")
        return 1
    print(report)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
