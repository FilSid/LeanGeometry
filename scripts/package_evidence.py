"""Validate separate-package reports without running commands or retrieving logs."""

import hashlib
import json
from pathlib import PureWindowsPath
import re

if __package__:
    from . import acceptance
else:
    import acceptance


def _unique_fields(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("Duplicate JSON field in separate package report.")
    return record


def parse(report, head):
    """Read a single unsigned record. The reviewer still checks the actual log."""
    if not (report.startswith("```json\n") and report.endswith("\n```")):
        raise ValueError("Expected one JSON block for a separate package.")
    review = json.loads(report[8:-4], object_pairs_hook=_unique_fields)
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
