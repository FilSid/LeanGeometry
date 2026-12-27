"""Issue main-library reports from independent reviews at one clean revision.

    python3 scripts/acceptance.py --provenance DIR REVIEW.json > REPORT.md
    python3 scripts/acceptance.py --provenance DIR --batch NEW_DIR REVIEW1.json REVIEW2.json ...

See docs/acceptance.md#build-provenance for the reviewed strict build record.
"""

import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import unicodedata
from textwrap import dedent, indent

ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = frozenset({"Quot.sound", "Classical.choice", "propext"})
CERTIFICATE_CHECKS = (
    ("python3", "scripts/check_dependency_lock.py"),
    ("python3", "scripts/check_imports.py"),
    ("lake", "build", "--wfail"),
    ("lake", "test", "--wfail"),
    ("lake", "env", "lean", "-DwarningAsError=true", "--run", "test/independent/LibraryAxioms.lean"),
)

# Keep the deployed base checker and historical certificates readable.
# Additional mandatory checks are recorded in the issuance log.
CHECKS = (
    ("python3", "scripts/check_independent.py", "--compiler-only"),
    *CERTIFICATE_CHECKS[:-1],
    ("python3", "scripts/check_samples.py", "--built"),
    ("python3", "scripts/check_external.py", "--build"),
    ("lake", "env", "python3", "scripts/check_independent.py"),
    CERTIFICATE_CHECKS[-1],
)
AXIOM_RECORD = re.compile(r"^'(\S+)' (?:does not depend on any axioms|depends on axioms: "
                          r"\[([\w.]+(?:,\s+[\w.]+)*)\])$", re.MULTILINE)

# Keep issuance and intake on the same Markdown format.
REVIEW_FIELDS = ("claim", "source", "author", "reviewer", "verdict", "comparison")
HEADER = """# LeanGeometry formalization certificate

**READY FOR FORMAL ACCEPTANCE** at `{revision}` for the following main-library claim only.

## Independent fidelity review"""
CHECKLIST = "\n".join(f"- `{shlex.join(command)}`" for command in CERTIFICATE_CHECKS)
CLIENT_HEADING = "Public client with defining modules, `assert_no_sorry`, signatures and transitive axioms"
MODULE = re.compile(r"LeanGeometry(?:\.[A-Za-z][A-Za-z0-9_]*)*")
IDENTIFIER = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
LIMITS = """The reviewer supplied the mathematical judgment. This unsigned record covers
the stated claim only. Other packages, parent claims and merge decisions
require separate evidence."""


def production():
    # Parsing archived reports and invoking independent clients need no producer module.
    if __package__:
        from . import build_provenance
    else:
        import build_provenance
    return build_provenance


def run(*args, source=None, env=None):
    print("Checking", shlex.join(args), file=sys.stderr, flush=True)
    proc = subprocess.run(args, cwd=ROOT, input=source, text=True, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        raise ValueError(f"Failed command `{shlex.join(args)}`")
    if env is not None:
        try:
            production().check_diagnostics(proc.stdout)
        except ValueError:
            print(proc.stdout, file=sys.stderr)
            raise
    return proc.stdout.strip()


def check_revision(revision):
    if run("git", "rev-parse", "HEAD") != revision:
        raise ValueError("The requested revision must match the current commit.")
    if run("git", "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("Expected a clean working tree at this revision.")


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


def identifier(name):
    return (isinstance(name, str) and IDENTIFIER.fullmatch(name) is not None
            and not {"_", "_root_", "_private"} & set(name.split(".")))


def validate_declarations(names):
    if (not isinstance(names, list) or not names or not all(map(identifier, names))
            or len(set(names)) != len(names)):
        raise ValueError("Expected distinct, exact Lean declaration names.")


def valid_provider(owner):
    return identifier(owner) and (owner.partition(".")[0] != "LeanGeometry" or MODULE.fullmatch(owner))


def _validate_main_review(review):
    validate_review(review)
    if review.get("package", "main") != "main":
        raise ValueError("Use separate evidence for a different package.")
    module = review.get("module")
    if not isinstance(module, str) or not MODULE.fullmatch(module):
        raise ValueError("Expected a main-library module.")
    names = review.get("declarations")
    validate_declarations(names)
    providers = review.get("providers", {})
    if (not isinstance(providers, dict) or not providers.keys() <= set(names)
            or not all(map(valid_provider, providers.values()))):
        raise ValueError("Expected a defining module for each listed provider.")
    for name in names:
        if not name.startswith("LeanGeometry.") and name not in providers:
            raise ValueError(f"Specify the exact defining module in providers for {name}.")


def validate(review):
    """Issuance and local reading always require the reviewed module on disk."""
    _validate_main_review(review)
    for module in {review["module"], *review.get("providers", {}).values()}:
        if MODULE.fullmatch(module) and not ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file():
            raise ValueError(f"{module} has no current library source.")


def public_client(module, names, providers=None):
    # getModuleIdxFor? alone also finds declarations from the private helper.
    # Only the advertised public import can supply the reviewed declarations.
    probe = f"module\npublic import {module}\nimport Mathlib.Util.AssertNoSorry\n"
    for name in names:
        if providers and name in providers:
            probe += f"-- Expected provider {name} {providers[name]}\n"
    probe += """open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [""" + ", ".join("`" + name for name in names) + """] do
    unless (env.find? n).isSome do throwError m!"Not exported: {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing provider: {n}"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"
"""
    for name in names:
        probe += f"#print sig {name}\nassert_no_sorry {name}\n#print axioms {name}\n"
    return probe


def _check_lean_output(audit, client, names, providers):
    """Check the shape and order of Lean's output. Only replay can verify the types."""
    # Strip the exact owner prefix before parsing signatures. A displaced
    # provider row must never be interpreted as the body of a printed type.
    owners = {}
    for name in names:
        row, _, client = client.partition("\n")
        prefix = f"Provider {name} "
        owner = row.removeprefix(prefix)
        if not row.startswith(prefix) or not valid_provider(owner):
            raise ValueError(f"Missing provider for {name}.")
        # Without a specific expectation only a library provider is admissible.
        expected = providers.get(name)
        if (expected and owner != expected) or (not expected and not MODULE.fullmatch(owner)):
            raise ValueError(f"Unexpected provider of {name}: {owner}.")
        owners[name] = owner
    if re.search(r"^Provider\b", client, re.MULTILINE):
        raise ValueError("Unexpected extra provider evidence.")
    summary = re.fullmatch(r"Checked ([1-9]\d*) declarations \((\d+) private\) in ([1-9]\d*) modules\. "
                           r"Axioms \[([^\]\n]*)\]", audit)
    # Lean wraps long lists after commas, especially for long declaration names.
    records = list(AXIOM_RECORD.finditer(client))
    if (not summary or [record[1] for record in records] != names
            or len(re.findall(r"^'\S+' ", client, re.MULTILINE)) != len(names)):
        raise ValueError("Incomplete or mismatched axiom evidence.")
    total, private, modules = map(int, summary.groups()[:3])
    if private > total:
        raise ValueError("More private declarations than total declarations.")

    def axiom_set(entries):
        used = set(re.split(r",\s+", entries)) if entries else set()
        if used - STANDARD_AXIOMS:
            raise ValueError("Unexpected axiom in certificate.")
        return used

    library_axioms = axiom_set(summary[4])
    signatures, axioms = {}, {}

    # Each #print sig precedes its own #print axioms. Structures can print
    # binders before the type, and levels and attributes appear in real output.
    header = re.compile(
        r"^(?:@\[[^\]\n]+\] )?(?P<modifiers>(?:(?:unsafe|partial|protected|meta) )*)"
        r"(?P<kind>theorem|def|opaque|structure|class|inductive|constructor|recursor) "
        r"(?P<name>[\w'.]+?)(?:\.\{[^}\n]+\})?(?=\s|$)", re.MULTILINE)
    start = 0
    for record in records:
        block = client[start:record.start()]
        printed = list(header.finditer(block))
        if (len(printed) != 1 or printed[0]["name"] != record[1]
                or printed[0]["modifiers"] not in ("", "protected ")):
            raise ValueError(f"Missing or mismatched signature for {record[1]}.")
        signature = printed[0]
        typed = block[signature.end():].split("\nnumber of parameters:", 1)[0]
        has_binders = signature["kind"] in {"class", "structure", "recursor"}
        if not re.search(r"\s:\s+\S" if has_binders else r"^\s+:\s+\S", typed):
            raise ValueError(f"Missing type for {record[1]}.")
        name = record[1]
        used = axiom_set(record[2])
        # The library audit traverses local definitions, including those
        # outside our namespace. A pure re-export need not be reachable.
        if MODULE.fullmatch(owners[name]) and not used <= library_axioms:
            raise ValueError(f"Local axioms for {name} exceed the library audit.")
        signatures[name] = block[signature.start():].rstrip()
        axioms[name] = sorted(used)
        start = record.end()
    if client[start:].strip():
        raise ValueError("Unexpected trailing client evidence.")
    return owners, signatures, axioms, (total, private, modules, tuple(sorted(library_axioms)))


def _check_library_audit(seen, review):
    """LibraryAxioms counts each local definition once per defining module."""
    audit = review["library_audit"]
    key = review["revision"], "main"
    previous, local = seen.setdefault(key, (audit, set()))
    if previous != audit:
        raise ValueError(f"Conflicting library audits for {review['revision']}: {previous} and {audit}.")
    local.update((owner, name) for name, owner in review["owners"].items() if MODULE.fullmatch(owner))
    total, private, _, _ = audit
    if len(local) > total - private:
        raise ValueError(f"Certified {len(local)} local definitions but the library audit lists "
                         f"only {total - private} nonprivate declarations.")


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
    imported = re.match(r"module\npublic import (\S+)\n", probe)
    names = re.findall(r"^assert_no_sorry (\S+)$", probe, re.MULTILINE)
    providers = dict(re.findall(r"^-- Expected provider (\S+) (\S+)$", probe, re.MULTILINE))
    if not imported or probe != public_client(imported[1], names, providers).rstrip():
        raise ValueError("Certificate import or client mismatch.")
    review.update(revision=revision, module=imported[1], declarations=names, summary=summary,
                  providers=providers, client_output=result)
    _validate_main_review(review)
    review["owners"], review["signatures"], review["axioms"], review["library_audit"] = _check_lean_output(
        audit.removeprefix(CHECKLIST + "\n\n"), result, names, providers)
    _check_library_audit({}, review)
    return review


def check_consistency(seen, review):
    """Compare per-entry evidence and the shared library audit within one batch or PR."""
    for name, owner in review["owners"].items():
        key = review["revision"], review["module"], name
        evidence = owner, review["signatures"][name], review["axioms"][name]
        previous = seen.setdefault(key, evidence)
        for label, old, new in zip(("providers", "signatures", "axiom sets"), previous, evidence):
            if old != new:
                raise ValueError(f"Conflicting {label} for {name} through {review['module']}. "
                                 "Replay both clients in the same trusted Lean environment.")
    _check_library_audit(seen, review)


def run_client(review, *, env=None):
    """Regenerate the probe from checked identifiers. Never run submitted text."""
    validate(review)
    return run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--stdin", env=env, source=public_client(review["module"], review["declarations"], review.get("providers")))


def _report(review, audit, client, *, seen=None):
    rev = review["revision"]
    probe = public_client(review["module"], review["declarations"], review.get("providers"))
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
    parsed = parse_certificate(report, rev)
    if seen is not None:
        check_consistency(seen, parsed)
    return report


def certificates(reviews, provenance=None):
    """Share only this run's repository checks. Return all reports or raise."""
    if not reviews:
        raise ValueError("Supply at least one independent review.")
    for i, review in enumerate(reviews, 1):
        try:
            validate(review)
            if review["revision"] != reviews[0]["revision"]:
                raise ValueError("All reviews must cover the same revision.")
        except ValueError as error:
            raise ValueError(f"Review {i}: {error}") from error

    rev = reviews[0]["revision"]
    check_revision(rev)
    with production().verified_build(ROOT, provenance, rev) as env:
        print("Root CI also verifies Starter in two configurations, the knowledge map and lock cleanliness.",
              file=sys.stderr)
        for command in CHECKS[:-1]:
            print(run(*command, env=env), file=sys.stderr)
        audit = run(*CHECKS[-1], env=env)
        print(audit, file=sys.stderr)

        reports, seen = [], {}
        for i, review in enumerate(reviews, 1):
            if len(reviews) > 1:
                check_revision(rev)
            try:
                reports.append(_report(review, audit, run_client(review, env=env), seen=seen))
            except ValueError as error:
                raise ValueError(f"Review {i} ({review['module']}): {error}") from error
        check_revision(rev)
    return reports


def certificate(review, provenance=None):
    return certificates([review], provenance)[0]


def unique_fields(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("Duplicate JSON field in review evidence.")
    return record


def _read_review(name):
    try:
        return json.loads(Path(name).read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    except ValueError as error:
        raise ValueError(f"{name}: {error}") from error


def _issue_batch(output, inputs, provenance):
    if output.resolve().is_relative_to(ROOT.resolve()):
        raise ValueError("Keep the batch output outside the checkout.")
    if output.exists() or output.is_symlink():
        raise ValueError("Choose a new output directory for the batch.")
    reviews = [_read_review(name) for name in inputs]
    # Stage beside the destination so a failed write cannot publish a subset.
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        reports = certificates(reviews, provenance)
        staged = Path(tmp) / "reports"
        staged.mkdir(mode=0o700)
        for i, report in enumerate(reports, 1):
            # Match the single-report CLI's print(report), including the final newline.
            (staged / f"{i}.md").write_text(report + "\n", encoding="utf-8")
        check_revision(reviews[0]["revision"])
        if output.exists() or output.is_symlink():
            raise ValueError("Batch destination appeared during verification.")
        staged.rename(output)


def main(args):
    review = None
    try:
        if args in (["-h"], ["--help"]):
            print(__doc__)
            return 0
        if args[:1] != ["--provenance"] or len(args) < 3:
            raise ValueError("Supply --provenance DIR first. See docs/acceptance.md#build-provenance.")
        provenance, args = Path(args[1]), args[2:]
        if args[:1] == ["--batch"] and len(args) >= 4:
            _issue_batch(Path(args[1]), args[2:], provenance)
            return 0
        if len(args) != 1 or args[0] == "--batch":
            raise ValueError(__doc__)
        review = _read_review(args[0])
        report = certificate(review, provenance)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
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
