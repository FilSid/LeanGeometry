"""Validate separate-package reports without running commands or retrieving logs."""

import hashlib
import json
from pathlib import PureWindowsPath
import re

if __package__:
    from . import acceptance, retirement
else:
    import acceptance
    import retirement


def parse(report, head):
    """Read a single unsigned record. The reviewer still checks the actual log."""
    if not (report.startswith("```json\n") and report.endswith("\n```")):
        raise ValueError("Expected one JSON block for a separate package.")
    review = json.loads(report[8:-4], object_pairs_hook=acceptance.unique_fields)
    acceptance.validate_review(review)
    if review["revision"] != head:
        raise ValueError("Wrong revision for a separate package.")
    package = review.get("package")
    if (not isinstance(package, str) or package == "main"
            or package.strip() != package or not package.isprintable()
            or "\\" in package or PureWindowsPath(package).drive
            or (package != "." and any(p in {"", ".", ".."} for p in package.split("/")))):
        raise ValueError("Expected a repository-relative separate package directory.")
    digest = review.get("log_sha256")
    if (not isinstance(digest, str) or not re.fullmatch("[0-9a-f]{64}", digest)
            or digest == hashlib.sha256(b"").hexdigest()):
        raise ValueError("Expected log_sha256 of a nonempty combined package log.")

    for field in ("build", "tests", "client", "axioms"):
        check = review.get(field)
        keys = {"command", "exit", "used"} if field == "axioms" else {"command", "exit"}
        if (not isinstance(check, dict) or check.keys() != keys
                or not isinstance(check["command"], str) or not check["command"].strip()
                or type(check["exit"]) is not int or check["exit"] != 0):
            raise ValueError(f"Expected successful separate package evidence for {field}.")
    used = review["axioms"]["used"]
    if not isinstance(used, list) or not all(
        isinstance(name, str) and name in acceptance.STANDARD_AXIOMS for name in used
    ):
        raise ValueError("Expected a list of standard axioms for the separate package.")
    return review


def check_retirements(reviews, entries, claims):
    packages = [r for r in reviews if "package" in r]
    for report in packages:
        if "retirement" in report and report["package"] not in entries:
            raise ValueError("Unexpected retirement evidence.")
    for package, entry in entries.items():
        records = [r for r in packages if r["package"] == package]
        if len(records) != 1 or records[0].get("retirement") != retirement.digest(entry):
            raise ValueError(f"Expected one matching retirement record for {package}.")
        report = records[0]
        if sum(r["log_sha256"] == report["log_sha256"] for r in packages) != 1:
            raise ValueError(f"Expected a dedicated retirement log for {package}.")
        if entry["destination"] != "main":
            replacements = [r for r in packages if r["package"] == entry["destination"]]
            if len(replacements) != 1:
                raise ValueError(f"Expected one independent report for {entry['destination']}.")
            records.extend(replacements)
        for record in records:
            for field, argv in retirement.commands(entry).items():
                if record[field]["command"] != " ".join(argv):
                    raise ValueError(f"Incorrect replacement command for {record['package']} {field}.")
            if set(record["axioms"]["used"]) != set(report["axioms"]["used"]):
                raise ValueError(f"Inconsistent replacement axiom report for {package}.")
        if entry["destination"] == "main":
            providers = {name for r in reviews if "package" not in r
                         for name, owner in r["owners"].items() if owner in entry["modules"]}
            if set(entry["declarations"].values()) - providers.intersection(claims):
                raise ValueError(f"Missing replacement claims or providers for {package}.")


def log_entries(retired):
    return {**retired, **{e["destination"]: e for e in retired.values() if e["destination"] != "main"}}


def check_log(data, report, entry):
    """Check local log bytes and all four phases. CI never fetches contributor URLs."""
    header = [f"Revision {report['revision']}", f"Package {report['package']}",
              f"Retirement {retirement.digest(entry)}"]
    lines = data.decode().splitlines()
    expected = [row for command in retirement.commands(entry).values()
                for row in ("$ " + " ".join(command), "Exit 0")]
    if (lines[:3] != header or [line for line in lines[3:] if line.startswith(("$ ", "Exit "))] != expected
            or lines[-1] != "Exit 0"):
        raise ValueError(f"Invalid retirement log for {report['package']}.")
    audit = "\n".join(lines[lines.index(expected[-2]) + 1:-1])
    used, names = retirement.audit_records(audit, entry)
    if used != set(report["axioms"]["used"]):
        raise ValueError("Retirement log and reported axioms disagree.")
    return names


def check_providers(entries, reviews, audits):
    """Compare physical providers when the local reader has both certificates and logs."""
    main = {p: e for p, e in entries.items() if e["destination"] == "main"}
    # A generated name mapped by one owner can also occur in another owner's modules.
    targets = {name for entry in main.values() for name in entry["declarations"].values()}
    certified = {(module, name) for review in reviews if "package" not in review
                 for name, module in review["owners"].items() if name in targets}
    for package, entry in main.items():
        modules = set(entry["modules"])
        expected = {(m, n) for m, n in audits[package] if n in targets}
        actual = {(m, n) for m, n in certified if m in modules}
        if expected != actual:
            module, name = min(expected ^ actual)
            raise ValueError(f"Replacement provider mismatch for {package}: {module}::{name}. "
                             "Compare the defining modules in the certificates and audit.")
