"""Preview evidence for proposed files or check local reports before opening a PR."""

import argparse
import hashlib
from pathlib import Path, PurePosixPath, PureWindowsPath
import subprocess
import sys

if __package__:
    from . import acceptance, ci_scope, package_evidence, pr_certificate
else:
    import acceptance
    import ci_scope
    import package_evidence
    import pr_certificate


def planned_path(path):
    # This validation is for typed paths only. Git names are already relative
    # and can contain literal backslashes, colons and non-UTF-8 bytes.
    name = PurePosixPath(path)
    if (not name.name or name.is_absolute() or PureWindowsPath(path).drive
            or ".." in name.parts or "\\" in path or path.endswith("/")):
        raise ValueError(f"Use a repository-relative file path for {path!r}.")
    return str(name)


def preview(paths, claims, *, diff=None):
    scopes = pr_certificate.required_scopes(paths) if diff is None else pr_certificate.evidence_scopes(diff)
    print(f"Planning for {len(paths)} path(s). Every PR into main needs CI verification.")
    for scope in sorted(scopes):
        if diff and scope in diff.retirements:
            dest = diff.retirements[scope]["destination"]
            print(f"- Retiring {scope} needs a current retirement report verifying {dest}.")
            continue
        evidence = "scripts/acceptance.py" if scope == "main" else "a separate package report"
        print(f"- {scope} needs independent review and {evidence} at the PR head.")
    if not scopes:
        print("CI only by path. Include independent evidence for any mathematical claim.")
    if claims:
        pr_certificate.validate_claims(claims)
        if diff is None:
            print("Preview only. Check the committed branch and reports with --base before delivery.")
            for name in claims:
                print("Claim:", name)
    elif "main" in scopes:
        print("Identify delivered public results with --expect NAME before comparing reports.")
    if scopes - {"main"}:
        print("Keep the combined log for each package and supply it with --log FILE.")
    print("Check docs/acceptance.md and verify that each new module enters the build and audit.")
    return scopes


def clean_head():
    if ci_scope.git("status", "--porcelain", "-z", "--untracked-files=all"):
        raise ValueError("Review the working tree first. Use --plan for uncommitted work.")
    return ci_scope.commit("HEAD")


def replay_clients(reviews, head):
    """Only use in a trusted local checkout. The PR collector never loads Lean."""
    if not reviews:
        raise ValueError("Replay requires at least one main-library certificate.")
    acceptance.check_revision(head)
    modules = sorted({review["module"] for review in reviews})
    acceptance.run("lake", "--no-cache", "build", "--no-build", "--wfail",
                   *("+" + module for module in modules))
    for review in reviews:
        if acceptance.run_client(review) != review["client_output"]:
            raise ValueError(f"Lean output differs from the certificate for {review['module']}.")
    acceptance.check_revision(head)
    print("Public clients reproduced the recorded types and axiom lists.")


def check(base, reports, claims, logs, replay):
    head = clean_head()
    target = ci_scope.commit(base)
    proposed = ci_scope.proposed_changes(target, head)
    print(f"Checking {head} against {base} ({target}).")
    expanded = pr_certificate.expand_claims(claims, proposed)
    required = preview(proposed.files, expanded, diff=proposed)
    reviews = pr_certificate.check_coverage(
        required, expanded, (path.read_text(encoding="utf-8").strip() for path in reports), head,
        retirements=proposed.retirements, inactive=proposed.inactive)
    digests = {}
    for path in logs:
        with path.open("rb") as stream:
            digests[hashlib.file_digest(stream, "sha256").hexdigest()] = path
    bound = package_evidence.log_entries(proposed.retirements)
    for review in reviews:
        if "package" in review and review["log_sha256"] not in digests:
            raise ValueError(f"Missing or mismatched --log for {review['package']}.")
        if "package" in review and review["package"] in bound:
            data = digests[review["log_sha256"]].read_bytes()
            if hashlib.sha256(data).hexdigest() != review["log_sha256"]:
                raise ValueError("Retirement log changed while checking.")
            package_evidence.check_log(data, review, bound[review["package"]])
    main = [review for review in reviews if "package" not in review]
    if replay:
        replay_clients(main, head)
    elif main:
        print("Client output not replayed. Use --replay only in a trusted checkout.")
    if clean_head() != head or ci_scope.commit(base) != target:
        raise ValueError("Base or HEAD changed while checking reports.")
    print("Local file and report checks passed. Review scope, independence and logs before merging.")
    if claims:
        print("Compare these targets with the diff. With authorization, copy them into the PR body.")
        for name in claims:
            print("Claim:", name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--plan", nargs="+", metavar="PATH", help="proposed repository files")
    action.add_argument("--base", metavar="REF", help="local ref for the intended upstream base")
    parser.add_argument("--report", action="append", default=[], type=Path,
                        help="one certificate comment saved locally, repeat for each")
    parser.add_argument("--expect", action="append", default=[], metavar="NAME",
                        help="local NAME or upstream reuse IMPORT::NAME, repeat for each target")
    parser.add_argument("--log", action="append", default=[], type=Path,
                        help="combined log from a separate package, repeat for additional logs")
    parser.add_argument("--replay", action="store_true",
                        help="run Lean on a trusted local checkout to compare main client output")
    args = parser.parse_args()
    if args.plan and (args.report or args.log or args.replay):
        parser.error("Use --base to check reports and logs or replay clients.")
    try:
        if args.plan:
            if any(Path(p).is_dir() for p in args.plan):
                parser.error("List individual proposed files, not directories.")
            preview([planned_path(p) for p in args.plan], args.expect)
        else:
            check(args.base, args.report, args.expect, args.log, args.replay)
    except subprocess.CalledProcessError:
        print("Check the repository, base ref and available Git history.", file=sys.stderr)
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
    else:
        return 0
    print("NOT READY. See AGENTS.md and CONTRIBUTING.md#before-opening-a-pr.", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
