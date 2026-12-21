"""Collect PR evidence after Lean CI. Read only the current PR and its own comments."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from . import acceptance, package_evidence
else:
    import acceptance
    import package_evidence


# GitHub's list-pull-request-files endpoint returns at most this many files.
MAX_PR_FILES = 3000
PACKAGE_INPUTS = {"lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json"}


def required_scopes(files):
    """Conservative path check. Reviewers still check coverage by mathematical content."""
    scopes = set()
    for change in files:
        paths = [change["filename"]]
        if change["status"] == "renamed":
            paths.append(change["previous_filename"])
        for path in paths:
            directory, _, name = path.rpartition("/")
            if name in PACKAGE_INPUTS and directory in {
                "examples/starter", "papers/Tosatti-KAWA", "papers/Tosatti-KAWA/QinBridge",
                "compat/qin", "compat/openga",
            }:
                scopes.add(directory)
            elif path.startswith("compat/") and path.endswith((".patch", ".py", ".lean")):
                scopes.add("/".join(path.split("/")[:2]))
            elif path.endswith(".lean"):
                if path == "LeanGeometry.lean" or path.startswith("LeanGeometry/"):
                    scopes.add("main")
                elif path.startswith("papers/Tosatti-KAWA/QinBridge/"):
                    scopes.add("papers/Tosatti-KAWA/QinBridge")
                elif not path.startswith(("test/", "scripts/", ".agents/")):
                    scopes.add("/".join(path.split("/")[:2]) if path.count("/") >= 2 else ".")
    return scopes


def check_coverage(required, claims, reports, head):
    """Match independent targets against the union of current, in-scope records."""
    if claims:
        acceptance.validate_declarations(claims)
    main, packages = [], []
    for report in reports:
        if report.startswith("# LeanGeometry formalization certificate"):
            main.append(acceptance.parse_certificate(report, head))
        else:
            packages.append(package_evidence.parse(report, head))
    scopes = {review["package"] for review in packages}
    if main:
        scopes.add("main")
    if required - scopes:
        raise ValueError("Missing current evidence for " + ", ".join(sorted(required - scopes)))
    if "main" in required and not claims:
        raise ValueError("List the delivered main declarations with --expect locally and Claim: on the PR.")
    covered = {name for review in main for name in review["declarations"]}
    missing = set(claims) - covered
    if missing:
        raise ValueError("No current certificate for " + ", ".join(sorted(missing)))
    return main, packages


def api(path):
    # Paths are constructed locally. Never follow URLs supplied by contributors.
    return json.loads(subprocess.check_output(["gh", "api", path], text=True))


def collect(repo, number, head, base, fetch=api):
    root = f"repos/{repo}"
    endpoint = f"{root}/pulls/{number}"
    pr = fetch(endpoint)
    if (pr["head"]["sha"] != head or pr["base"]["sha"] != base or pr["base"]["ref"] != "main"
            or pr["base"]["repo"]["full_name"] != repo or pr["state"] != "open"):
        raise ValueError("PR revision changed or no longer open against main.")
    count = pr["changed_files"]
    if not 0 < count <= MAX_PR_FILES:
        raise ValueError("Cannot verify the whole PR file list. Split the change.")
    files = []
    for page in range(1, (count + 99) // 100 + 1):
        files.extend(fetch(f"{endpoint}/files?per_page=100&page={page}"))
    if len(files) != count or len({c["filename"] for c in files}) != count:
        raise ValueError("Incomplete PR file list.")
    required = required_scopes(files)
    body = [line.strip() for line in (pr["body"] or "").splitlines()]
    links = [line.removeprefix("Certificate:").strip() for line in body if line.startswith("Certificate:")]
    claims = [line.removeprefix("Claim:").strip() for line in body if line.startswith("Claim:")]
    reports = {}
    for link in links:
        match = re.fullmatch(re.escape(f"https://github.com/{repo}/pull/{number}#issuecomment-")
                             + r"([0-9]+)", link)
        if not match:
            raise ValueError("Link the full certificate in a comment on this PR.")
        cid = str(int(match[1]))
        if cid in reports:
            raise ValueError("Link each comment once.")
        comment = fetch(f"{root}/issues/comments/{cid}")
        if comment["issue_url"] != f"https://api.github.com/{root}/issues/{number}":
            raise ValueError("Certificate belongs to another PR.")
        report = comment["body"].replace("\r\n", "\n").strip()
        reports[cid] = report
    check_coverage(required, claims, reports.values(), head)
    current = fetch(endpoint)
    if (current["head"]["sha"] != head or current["base"]["sha"] != base or
            current["base"]["ref"] != "main" or current["base"]["repo"]["full_name"] != repo or
            current["body"] != pr["body"] or current["state"] != "open"):
        raise ValueError("PR changed while collecting evidence.")
    return reports, claims


def main():
    env = os.environ
    repo, number = env["GITHUB_REPOSITORY"], int(env["PR_NUMBER"])
    head, base, merge = env["PR_HEAD"], env["PR_BASE"], env["GITHUB_SHA"]
    try:
        reports, claims = collect(repo, number, head, base)
    except (KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        # Avoid interpreting untrusted report text as runner commands.
        print("PR certificate unavailable.", ascii(str(error)), file=sys.stderr)
        return 1
    directory = Path(env["RUNNER_TEMP"]) / "pr-evidence"
    directory.mkdir()
    lines = ["## LeanGeometry PR verification certificate", "",
             f"{repo} #{number} · head `{head}`", "",
             f"Lean CI passed on test merge `{merge}` against base `{base}`.", "",
             "The maintainer checks scope, independence and package logs before merge. "
             "Only the attached mathematical verdicts cover claims."]
    if claims:
        lines.append("\nDeclared main targets matched by name in the submitted evidence")
        lines.extend(f"- `{name}`" for name in claims)
    if not reports:
        lines.append("\nChecks only. No mathematical claim certified.")
    for cid, report in reports.items():
        data = report.encode()
        (directory / f"{cid}.txt").write_bytes(data)
        lines.append(f"\n[Record {cid}](https://github.com/{repo}/pull/{number}#issuecomment-{cid})"
                     f" · SHA-256 `{hashlib.sha256(data).hexdigest()}`")
    summary = "\n".join(lines) + "\n"
    (directory / "verification.md").write_text(summary)
    with open(env["GITHUB_STEP_SUMMARY"], "a") as stream:
        stream.write(summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
