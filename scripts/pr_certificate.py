"""Verify the tested PR after Lean CI. Collect reports only for package and migration work."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from . import acceptance, ci_scope, package_evidence, retirement
else:
    import acceptance
    import ci_scope
    import package_evidence
    import retirement


STEP_SUMMARY_BYTES = 1024 * 1024
PACKAGE_INPUTS = {"lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json"}


paper_config = ci_scope.paper_config


def required_scopes(paths, *, retirements=None):
    """Choose formal reports from the actual change, never from the PR description."""
    packages = (ci_scope.ALL - {ci_scope.ROOT}) | {"examples/starter", "compat/qin", "compat/openga"}
    packages |= {pkg for p in paths if (pkg := paper_config(p))}
    scopes = set()
    for path in paths:
        directory, _, name = path.rpartition("/")
        if path.startswith("external/") and path.count("/") >= 2 and (
            name in PACKAGE_INPUTS or name == "SOURCE_MAP.json" or path.endswith(".lean")
        ):
            scopes.add("/".join(path.split("/")[:2]))
        elif path == "examples/starter/mathlib.toml" or (name in PACKAGE_INPUTS and directory in packages):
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
    entries = retirements or {}
    scopes.update(entries)
    scopes.update(r["destination"] for r in entries.values())
    # Independent projects and mixed changes retain every affected scope.
    # A lock change alone still requires CI and public interface review.
    if scopes == {"main"} and not any(
            path in PACKAGE_INPUTS or path in {"docs/upstreams.json", retirement.MANIFEST}
            for path in paths):
        return set()
    return scopes


def evidence_scopes(diff):
    required = required_scopes(diff.files, retirements=diff.retirements)
    if diff.merge_files and not diff.merge_files.keys() <= diff.files.keys():
        combined = required_scopes(diff.files.keys() | diff.merge_files.keys(), retirements=diff.retirements)
        if combined - required:
            raise ValueError("Test merge adds package or migration obligations. Refresh the PR head.")
    return required


def distinct(claims):
    seen = set()
    for claim in claims:
        if claim in seen:
            raise ValueError(f"Duplicate claim: {claim}. List each name or retirement token once.")
        seen.add(claim)


def expand_claims(claims, diff):
    """Permit a digest-bound set of mapped targets when the PR body would overflow."""
    distinct(claims)
    groups = {"retirement/" + retirement.digest(entry): sorted(set(entry["declarations"].values()))
              for entry in (diff.retirements or {}).values() if entry["destination"] == "main"}
    for claim in claims:
        if claim.startswith("retirement/") and claim not in groups:
            raise ValueError(f"Unknown retirement token {claim}. Recompute the digest at this head.")
    # Two different migrations can carry the same historical name. Keep
    # both obligations in diff.retirements for per-package provider checks.
    return list(dict.fromkeys(target for name in claims for target in groups.get(name, [name])))


def validate_claims(claims):
    distinct(claims)
    for claim in claims:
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


def check_coverage(required, claims, reports, head, *, retirements=None, inactive=()):
    """Return checked records in input order so CI can link each target to its evidence."""
    validate_claims(claims)
    entries = retirements or {}
    required = required | entries.keys() | {r["destination"] for r in entries.values()}
    reviews, scopes, covered = [], set(), set()
    seen = {}
    for report in reports:
        if report.startswith("# LeanGeometry formalization certificate"):
            review = acceptance.parse_certificate(report, head)
            acceptance.check_consistency(seen, review)
            covered.update(claim_keys(review))
            scopes.add("main")
        else:
            review = package_evidence.parse(report, head)
            if review["package"] in inactive and review["package"] not in entries:
                raise ValueError("Do not report a current build for an already retired package.")
            scopes.add(review["package"])
        reviews.append(review)
    if required - scopes:
        raise ValueError("Missing current evidence for " + ", ".join(sorted(required - scopes)))
    if "main" in required and not claims:
        raise ValueError("List the delivered main declarations with --expect locally and Claim: on the PR.")
    missing = set(claims) - covered
    if missing:
        raise ValueError("No current certificate for " + ", ".join(sorted(missing)))
    package_evidence.check_retirements(reviews, entries, claims)
    return reviews


def body_fields(text):
    lines = [line.strip() for line in text.splitlines()]
    return ([line.removeprefix("Claim:").strip() for line in lines if line.startswith("Claim:")],
            [line.removeprefix("Certificate:").strip() for line in lines if line.startswith("Certificate:")])


def api(path):
    # Paths are constructed locally. Never follow URLs supplied by contributors.
    return json.loads(subprocess.check_output(["gh", "api", path], text=True))


def collect(repo, number, head, base, *, merge, checked, fetch=api):
    root = f"repos/{repo}"
    endpoint = f"{root}/pulls/{number}"

    def current_pr():
        pr = fetch(endpoint)
        target = pr["base"]
        if (pr["number"] != number or pr["merge_commit_sha"] != merge
                or pr["head"]["sha"] != head or target["sha"] != base or target["ref"] != "main"
                or target["repo"]["full_name"] != repo or pr["state"] != "open"):
            raise ValueError("PR revision changed or no longer open against main.")
        return pr

    pr = current_pr()
    if not merge or ci_scope.commit("HEAD") != base:
        raise ValueError("Missing test merge or checker checkout differs from the PR base.")
    proposed = ci_scope.proposed_changes(base, head, merge=merge)
    # During registration the base policy knows only the old projects. Match
    # every extra runner to an actual paper configuration on this PR.
    new = {p for path, status in proposed.files.items() if status != "D"
           if (p := paper_config(path))} - ci_scope.ALL
    active = ci_scope.ALL - proposed.inactive
    if checked - active != new or (new and not active <= checked):
        raise ValueError("Invalid CI scope for paper registration.")
    if not proposed.projects <= checked:
        raise ValueError("PR or test merge requires additional Lean verification.")
    required = evidence_scopes(proposed)
    original = pr["body"]
    result = ({}, [], [])
    if required:
        result = collect_reports(repo, number, head, proposed, required, original or "", fetch)
    if current_pr()["body"] != original:
        raise ValueError("PR changed while collecting evidence.")
    return result


def collect_reports(repo, number, head, proposed, required, text, fetch):
    root = f"repos/{repo}"
    raw, links = body_fields(text)
    claims = expand_claims(raw, proposed)

    def read_comment(cid):
        comment = fetch(f"{root}/issues/comments/{cid}")
        if (comment["id"] != int(cid)
                or comment["issue_url"] != f"https://api.github.com/{root}/issues/{number}"):
            raise ValueError("Certificate belongs to another PR.")
        if not isinstance(comment["body"], str):
            raise ValueError(f"Missing certificate text for comment {cid}.")
        return comment["body"]

    comments = {}
    for link in links:
        match = re.fullmatch(re.escape(f"https://github.com/{repo}/pull/{number}#issuecomment-")
                             + r"([0-9]+)", link)
        if not match:
            raise ValueError("Link the full certificate in a comment on this PR.")
        cid = str(int(match[1]))
        if cid in comments:
            raise ValueError("Link each comment once.")
        comments[cid] = read_comment(cid)
    reports = {cid: body.replace("\r\n", "\n").strip() for cid, body in comments.items()}
    reviews = check_coverage(required, claims, reports.values(), head,
                             retirements=proposed.retirements, inactive=proposed.inactive)
    # Comment-only edits need not trigger a new PR event. Recheck origin
    # and content before issuing the receipt for this snapshot.
    for cid, body in comments.items():
        if read_comment(cid) != body:
            raise ValueError(f"Certificate comment {cid} changed during collection. Recheck the evidence.")
    return reports, claims, reviews


def verify_matrix(targets, runners):
    if (not isinstance(targets, list) or not all(isinstance(t, str) and re.fullmatch(r"[\w./ -]+", t)
                                                 for t in targets)
            or len(targets) != len(set(targets)) or not isinstance(runners, list)):
        raise ValueError("Invalid CI scope.")
    assigned = []
    for row in runners:
        if not isinstance(row, dict) or not isinstance(row.get("package"), str):
            raise ValueError("Invalid runner.")
        assigned.append(row["package"])
        if row == {"package": ci_scope.KAWA, "also": ci_scope.BRIDGE}:
            assigned.append(ci_scope.BRIDGE)
        elif set(row) != {"package"}:
            raise ValueError("Invalid downstream runner.")
    if sorted(assigned) != sorted(targets):
        raise ValueError("Runner matrix does not match CI scope.")


def main():
    env = os.environ
    repo, number = env["GITHUB_REPOSITORY"], int(env["PR_NUMBER"])
    head, base, merge = env["PR_HEAD"], env["PR_BASE"], env["GITHUB_SHA"]
    try:
        targets = json.loads(env["CI_SCOPE"])
        verify_matrix(targets, json.loads(env["CI_RUNNERS"], object_pairs_hook=acceptance.unique_fields))
        reports, claims, reviews = collect(repo, number, head, base, merge=merge, checked=set(targets))
    except (KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        # Avoid interpreting untrusted report text as runner commands.
        print("PR verification failed.", ascii(str(error)), file=sys.stderr)
        return 1
    directory = Path(env["RUNNER_TEMP"]) / "pr-evidence"
    directory.mkdir()
    result = "Documentation checks passed. Lean build and audits were skipped"
    if targets:
        tested = ", ".join("LeanGeometry" if p == ci_scope.ROOT else p for p in targets)
        result = f"Build, tests and audits passed for {tested}"
    lines = ["## LeanGeometry PR verification", "",
             f"{repo} #{number} · head `{head}`", "",
             f"{result} on test merge `{merge}` against base `{base}`.", ""]
    if reports:
        lines.append(f"CI checked the revision, report structure and coverage of {len(claims)} "
                     "distinct declared main targets. The maintainer checks the full diff for omissions, "
                     "review independence, package logs and build provenance. "
                     "CI makes no mathematical verdict and cannot attest to upstream cache production.")
    else:
        lines.append("CI verified the PR revision and build coverage. No certificate was required. "
                     "Mathematical changes still require independent review of the source, "
                     "statement and downstream use. CI makes no mathematical verdict.")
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
            if "retirement" in review:
                dest = retirement.SUCCESSORS[package][0]
                lines.append(f"- Retired {scope} · replacement `{dest}` · mapping SHA-256 `{review['retirement']}`"
                             f" · reported log SHA-256 `{review['log_sha256']}`")
            else:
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
    data = summary.encode("utf-8")
    (directory / "verification.md").write_bytes(data)
    if len(data) > STEP_SUMMARY_BYTES:
        summary = "\n".join(lines[:7]) + (
            f"\n\nFull receipt for {len(reports)} records in the artifact verification.md "
            f"({len(data)} bytes, SHA-256 `{hashlib.sha256(data).hexdigest()}`).\n")
    with open(env["GITHUB_STEP_SUMMARY"], "a") as stream:
        stream.write(summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
