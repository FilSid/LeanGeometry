"""Produce a revision-specific main-library acceptance report from an independent review."""

import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import unicodedata
from textwrap import dedent, indent

ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = frozenset({"Quot.sound", "Classical.choice", "propext"})
CHECKS = (
    ("python3", "scripts/check_dependency_lock.py"),
    ("python3", "scripts/check_imports.py"),
    ("lake", "build", "--wfail"),
    ("lake", "test", "--wfail"),
    ("lake", "env", "lean", "-DwarningAsError=true", "--run", "test/independent/LibraryAxioms.lean"),
)

# Keep issuance and intake on the same Markdown format.
REVIEW_FIELDS = ("claim", "source", "author", "reviewer", "verdict", "comparison")
FIELDS = ("revision", *REVIEW_FIELDS, "module")
HEADER = """# LeanGeometry formalization certificate

**READY FOR FORMAL ACCEPTANCE** at `{revision}` for the following main-library claim only.

## Independent fidelity review"""
CHECKLIST = "\n".join(f"- `{shlex.join(command)}`" for command in CHECKS)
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


def validate_review(review):
    """Check the recorded independent verdict shared by all packages."""
    if not isinstance(review, dict):
        raise ValueError("Expected one independent review.")
    for key in ("revision", *REVIEW_FIELDS):
        value = review.get(key)
        if (not isinstance(value, str) or not value or value != value.strip()
                or re.fullmatch(r"<[^<>]+>", value)
                or (key != "verdict" and value.casefold() in {"pending", "todo", "tbd", "n/a"})):
            raise ValueError(f"Missing or malformed review field `{key}`.")
    if review["verdict"] != "pass":
        raise ValueError("Independent review has not passed.")
    # Catch spelling variants of a self-review, without inferring real identities.
    def label(value):
        if any(unicodedata.category(c) in {"Cc", "Cf"} for c in value):
            raise ValueError("Use visible, single-line author and reviewer names.")
        return " ".join(unicodedata.normalize("NFKC", value).casefold().split())

    if label(review["author"]) == label(review["reviewer"]):
        raise ValueError("The author cannot issue the independent verdict.")


def validate_declarations(names):
    if not isinstance(names, list) or not names or not all(
        isinstance(n, str) and re.fullmatch(r"LeanGeometry(?:\.[^\W\d][\w']*)+", n) for n in names
    ):
        raise ValueError("Expected fully qualified LeanGeometry declarations.")


def _validate_main_review(review):
    validate_review(review)
    module = review.get("module")
    if (not isinstance(module, str)
            or not re.fullmatch(r"LeanGeometry(?:\.[A-Za-z][A-Za-z0-9_]*)*", module)):
        raise ValueError("Expected a main-library module.")
    validate_declarations(review.get("declarations"))


def validate(review):
    """Issuance and local reading always require the reviewed module on disk."""
    _validate_main_review(review)
    if not ROOT.joinpath(*review["module"].split(".")).with_suffix(".lean").is_file():
        raise ValueError("The reviewed import has no current library source.")


def public_client(module, names):
    probe = f"module\nimport {module}\nimport Mathlib.Util.AssertNoSorry\n"
    for name in names:
        probe += f"#print sig {name}\nassert_no_sorry {name}\n#print axioms {name}\n"
    return probe


def _check_lean_output(audit, client, names):
    """Check the shape and order of Lean's output. Only replay can verify the types."""
    summary = re.fullmatch(r"Checked [1-9]\d* declarations \(\d+ private\) in [1-9]\d* modules\. "
                           r"Axioms \[([^\]\n]*)\]", audit)
    # Lean wraps long lists after commas, especially for long declaration names.
    records = list(re.finditer(r"^'(\S+)' (?:does not depend on any axioms|depends on axioms: "
                               r"\[([\w.]+(?:,\s+[\w.]+)*)\])$", client, re.MULTILINE))
    if (not summary or [record[1] for record in records] != names
            or len(re.findall(r"^'\S+' ", client, re.MULTILINE)) != len(names)):
        raise ValueError("Incomplete or mismatched axiom evidence.")
    for entries in [summary[1], *(record[2] for record in records)]:
        if entries and set(re.split(r",\s+", entries)) - STANDARD_AXIOMS:
            raise ValueError("Unexpected axiom in certificate.")

    # Each #print sig precedes its own #print axioms. Structures can print
    # binders before the type, and levels and attributes appear in real output.
    header = re.compile(
        r"^(?:@\[[^\]\n]+\] )?(?:(?:unsafe|partial|protected|meta) )*"
        r"(theorem|def|opaque|structure|class|inductive|constructor|recursor) "
        r"([\w'.]+?)(?:\.\{[^}\n]+\})?(?=\s|$)", re.MULTILINE)
    start = 0
    for record in records:
        block = client[start:record.start()]
        printed = list(header.finditer(block))
        if len(printed) != 1 or printed[0][2] != record[1]:
            raise ValueError(f"Missing or mismatched signature for {record[1]}.")
        signature = printed[0]
        typed = block[signature.end():].split("\nnumber of parameters:", 1)[0]
        has_binders = signature[1] in {"class", "structure", "recursor"}
        if not re.search(r"\s:\s+\S" if has_binders else r"^\s+:\s+\S", typed):
            raise ValueError(f"Missing type for {record[1]}.")
        start = record.end()
    if client[start:].strip():
        raise ValueError("Unexpected trailing client evidence.")


def parse_certificate(report, revision):
    """Read one unsigned record without executing code or requiring the PR checkout."""
    prefix = HEADER.format(revision=revision) + "\n\n"
    if not isinstance(report, str) or not report.startswith(prefix):
        raise ValueError("Expected a certificate for this revision.")
    if "\n" + HEADER.splitlines()[0] + "\n" in report:
        raise ValueError("Expected exactly one certificate.")
    summary, _, evidence = report[len(prefix):].partition("\n\n## Passed checks\n\n")
    # Split only on the printer's field labels. Keep multiline prose and limits.
    summary = dedent(summary)
    labels = [f"{key.title():12}" for key in REVIEW_FIELDS]
    parts = re.split("^(" + "|".join(labels) + ")", summary, flags=re.MULTILINE)
    if parts[0] or parts[1::2] != labels:
        raise ValueError("Incomplete or ambiguous certificate review.")
    review = {key: value.removesuffix("\n")
              for key, value in zip(REVIEW_FIELDS, parts[2::2], strict=True)}

    audit, _, client = evidence.partition(f"\n\n{CLIENT_HEADING}\n\n```lean\n")
    probe, _, output = client.partition("\n```\n\n```text\n")
    result, end, extra = output.partition("\n```\n\n" + LIMITS)
    if (not audit.startswith(CHECKLIST + "\n\n") or not audit[len(CHECKLIST):].strip()
            or not result.strip() or not end or extra.strip()):
        raise ValueError("Incomplete certificate evidence.")
    imported = re.match(r"module\nimport (\S+)\n", probe)
    names = re.findall(r"^assert_no_sorry (\S+)$", probe, re.MULTILINE)
    if not imported or probe != public_client(imported[1], names).rstrip():
        raise ValueError("Certificate import or client mismatch.")
    review.update(revision=revision, module=imported[1], declarations=names, summary=summary,
                  client_output=result)
    _validate_main_review(review)
    _check_lean_output(audit.removeprefix(CHECKLIST + "\n\n"), result, names)
    return review


def run_client(review):
    """Regenerate the probe from checked identifiers. Never run submitted text."""
    validate(review)
    return run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--stdin", source=public_client(review["module"], review["declarations"]))


def certificate(review):
    validate(review)
    rev = review["revision"]
    check_revision(rev)
    probe = public_client(review["module"], review["declarations"])
    for command in CHECKS[:-1]:
        print(run(*command), file=sys.stderr)
    audit = run(*CHECKS[-1])
    print(audit, file=sys.stderr)
    client = run_client(review)
    check_revision(rev)
    summary = "\n".join(indent(f"{k.title():12}{review[k]}", "    ") for k in REVIEW_FIELDS)
    report = f"""{HEADER.format(revision=rev)}

{summary}

## Passed checks

{CHECKLIST}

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
    # A successful process can still produce truncated or unexpected output.
    # Enforce the same format here, at PR intake and in the proof reader.
    parse_certificate(report, rev)
    return report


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
