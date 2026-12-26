"""Collect PR evidence after Lean CI. Read only the current PR and its own comments."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from . import acceptance, ci_scope, package_evidence
else:
    import acceptance
    import ci_scope
    import package_evidence


# GitHub's list-pull-request-files endpoint returns at most this many files.
MAX_PR_FILES = 3000
PACKAGE_INPUTS = {"lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json"}


def paths_of(change):
    yield change["filename"]
    if change["status"] == "renamed":
        yield change["previous_filename"]


def paper_config(path):
    directory, _, name = path.rpartition("/")
    if directory.startswith("papers/") and name in {"lakefile.toml", "lakefile.lean"}:
        return directory
    return None


def required_scopes(files):
    """Conservative path check. Reviewers still check coverage by mathematical content."""
    paths = [p for change in files for p in paths_of(change)]
    packages = (ci_scope.ALL - {ci_scope.ROOT}) | {"examples/starter", "compat/qin", "compat/openga"}
    packages |= {pkg for p in paths if (pkg := paper_config(p))}
    scopes = set()
    for path in paths:
        directory, _, name = path.rpartition("/")
        if path == "examples/starter/mathlib.toml" or (name in PACKAGE_INPUTS and directory in packages):
            scopes.add(directory)
        elif client := ci_scope.paper_client(path):
            scopes.add(client)
        elif path.startswith("compat/") and path.endswith((".patch", ".py", ".lean")):
            scopes.add("/".join(path.split("/")[:2]))
        elif path.endswith(".lean"):
            if path == "LeanGeometry.lean" or path.startswith("LeanGeometry/"):
                scopes.add("main")
            elif not path.startswith(("test/", "scripts/", ".agents/")):
                # A bridge can have its own Lake project inside a parent paper.
                owners = (p for p in packages if path.startswith(p + "/"))
                fallback = "/".join(path.split("/")[:2]) if path.count("/") >= 2 else "."
                scopes.add(max(owners, key=len, default=fallback))
    return scopes


def validate_claims(claims):
    seen = set()
    for claim in claims:
        if claim in seen:
            raise ValueError(f"Duplicate claim: {claim}")
        seen.add(claim)
        module, sep, name = claim.rpartition("::")
        if not acceptance.identifier(name) or (sep and not acceptance.MODULE.fullmatch(module)):
            raise ValueError("Expected a local NAME or upstream reuse IMPORT::NAME.")


def claim_keys(review):
    """An upstream result is evidence only for reuse via this exact import."""
    for name, owner in review["owners"].items():
        if not acceptance.MODULE.fullmatch(owner):
            yield f"{review['module']}::{name}"
        else:
            yield name


def check_coverage(required, claims, reports, head):
    """Return checked records in input order so CI can link each target to its evidence."""
    validate_claims(claims)
    reviews, scopes, covered = [], set(), set()
    providers = {}
    for report in reports:
        if report.startswith("# LeanGeometry formalization certificate"):
            review = acceptance.parse_certificate(report, head)
            for name, owner in review["owners"].items():
                if providers.setdefault((review["module"], name), owner) != owner:
                    raise ValueError(f"Conflicting providers for {name} through {review['module']}.")
            covered.update(claim_keys(review))
            scopes.add("main")
        else:
            review = package_evidence.parse(report, head)
            scopes.add(review["package"])
        reviews.append(review)
    if required - scopes:
        raise ValueError("Missing current evidence for " + ", ".join(sorted(required - scopes)))
    if "main" in required and not claims:
        raise ValueError("List the delivered main declarations with --expect locally and Claim: on the PR.")
    missing = set(claims) - covered
    if missing:
        raise ValueError("No current certificate for " + ", ".join(sorted(missing)))
    return reviews


def api(path):
    # Paths are constructed locally. Never follow URLs supplied by contributors.
    return json.loads(subprocess.check_output(["gh", "api", path], text=True))


def collect(repo, number, head, base, fetch=api, *, checked=ci_scope.ALL):
    root = f"repos/{repo}"
    endpoint = f"{root}/pulls/{number}"

    def current_pr():
        pr = fetch(endpoint)
        target = pr["base"]
        if (pr["head"]["sha"] != head or target["sha"] != base or target["ref"] != "main"
                or target["repo"]["full_name"] != repo or pr["state"] != "open"):
            raise ValueError("PR revision changed or no longer open against main.")
        return pr

    pr = current_pr()
    count = pr["changed_files"]
    if not 0 < count <= MAX_PR_FILES:
        raise ValueError("Cannot verify the whole PR file list. Split the change.")
    files = []
    for page in range(1, (count + 99) // 100 + 1):
        files.extend(fetch(f"{endpoint}/files?per_page=100&page={page}"))
    if len(files) != count or len({c["filename"] for c in files}) != count:
        raise ValueError("Incomplete PR file list.")
    # During registration the base policy knows only the old projects. Match
    # every extra runner to an actual paper configuration on this PR.
    new = {p for c in files if c["status"] != "removed"
           if (p := paper_config(c["filename"]))} - ci_scope.ALL
    if checked - ci_scope.ALL != new or (new and not ci_scope.ALL <= checked):
        raise ValueError("Invalid CI scope for paper registration.")
    if any(not ci_scope.projects(p) <= checked for change in files for p in paths_of(change)):
        raise ValueError("PR file list requires additional Lean verification.")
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
    reviews = check_coverage(required, claims, reports.values(), head)
    if current_pr()["body"] != pr["body"]:
        raise ValueError("PR changed while collecting evidence.")
    return reports, claims, reviews


def main():
    env = os.environ
    repo, number = env["GITHUB_REPOSITORY"], int(env["PR_NUMBER"])
    head, base, merge = env["PR_HEAD"], env["PR_BASE"], env["GITHUB_SHA"]
    try:
        targets = json.loads(env["CI_SCOPE"])
        if not isinstance(targets, list) or not all(re.fullmatch(r"[\w./ -]+", t) for t in targets):
            raise ValueError("Invalid CI scope.")
        reports, claims, reviews = collect(repo, number, head, base, checked=set(targets))
    except (KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        # Avoid interpreting untrusted report text as runner commands.
        print("PR certificate unavailable.", ascii(str(error)), file=sys.stderr)
        return 1
    directory = Path(env["RUNNER_TEMP"]) / "pr-evidence"
    directory.mkdir()
    result = "Documentation checks passed. Lean build and audits were skipped"
    if targets:
        tested = ", ".join("LeanGeometry" if p == ci_scope.ROOT else p for p in targets)
        result = f"Build, tests and audits passed for {tested}"
    lines = ["## LeanGeometry PR verification certificate", "",
             f"{repo} #{number} · head `{head}`", "",
             f"{result} on test merge `{merge}` against base `{base}`.", "",
             f"CI checked the revision, report structure and coverage of {len(claims)} "
             "distinct declared main targets. The maintainer checks the full diff for omissions, "
             "review independence, package logs and build provenance. "
             "CI makes no mathematical verdict and cannot attest to upstream cache production."]
    if not reports:
        lines.append("\nChecks only. No mathematical claim certified.")
    targets = set(claims)
    for (cid, report), review in zip(reports.items(), reviews, strict=True):
        data = report.encode()
        (directory / f"{cid}.txt").write_bytes(data)
        lines.append(f"\n[Record {cid}](https://github.com/{repo}/pull/{number}#issuecomment-{cid})"
                     f" · SHA-256 `{hashlib.sha256(data).hexdigest()}`")
        # Never render submitted prose, commands or arbitrary path markup in Actions.
        if "package" in review:
            package = review["package"]
            scope = f"`{package}`" if re.fullmatch(r"[\w./-]+", package) else "see archived record"
            lines.append(f"- Separate package {scope} · reported log SHA-256 `{review['log_sha256']}`")
        else:
            lines.append(f"- Submitted import `{review['module']}`")
            matched = targets.intersection(claim_keys(review))
            for key in sorted(matched):
                _, reuse, name = key.rpartition("::")
                if reuse:
                    lines.append(f"- Reuses `{name}` from `{review['owners'][name]}`")
                else:
                    lines.append(f"- Local declaration `{name}` from `{review['owners'][name]}`")
            if not matched:
                lines.append("- No declared main target matched this record.")
    summary = "\n".join(lines) + "\n"
    (directory / "verification.md").write_text(summary)
    with open(env["GITHUB_STEP_SUMMARY"], "a") as stream:
        stream.write(summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
