"""Preview evidence for proposed files or check local reports before opening a PR."""

import argparse
import hashlib
from pathlib import Path, PurePosixPath, PureWindowsPath
import subprocess
import sys

if __package__:
    from . import acceptance, pr_certificate
else:
    import acceptance
    import pr_certificate


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def preview(paths, claims):
    files = []
    for path in paths:
        name = PurePosixPath(path)
        if (not name.name or name.is_absolute() or PureWindowsPath(path).drive
                or ".." in name.parts or "\\" in path or path.endswith("/")):
            raise ValueError(f"Use a repository-relative file path for {path!r}.")
        files.append(dict(filename=str(name), status="proposed"))
    scopes = pr_certificate.required_scopes(files)
    print(f"Planning for {len(files)} file(s). Every PR into main needs CI verification.")
    for scope in sorted(scopes):
        evidence = "scripts/acceptance.py" if scope == "main" else "a separate package report"
        print(f"- {scope} needs independent review and {evidence} at the PR head.")
    if not scopes:
        print("CI only by path. Include independent evidence for any mathematical claim.")
    if claims:
        pr_certificate.validate_claims(claims)
        print("Compare these targets with the diff. Copy the following lines into the PR body.")
        for name in claims:
            print("Claim:", name)
    elif "main" in scopes:
        print("Identify delivered public results with --expect NAME before comparing reports.")
    if scopes - {"main"}:
        print("Keep the combined log for each package and supply it with --log FILE.")
    print("Check docs/acceptance.md and verify that each new module enters the build and audit.")
    return scopes


def clean_head():
    if git("status", "--porcelain", "--untracked-files=all"):
        raise ValueError("Review the working tree first. Use --plan for uncommitted work.")
    return git("rev-parse", "HEAD").strip()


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
    target = git("rev-parse", "--verify", "--end-of-options", base + "^{commit}").strip()
    ancestor = git("merge-base", target, head).strip()
    # Seeing a move as a deletion and addition checks both packages.
    diff = ("diff", "--no-relative", "--name-only", "-z")
    paths = git(*diff, "--no-renames", ancestor, head, "--").split("\0")[:-1]
    if not paths:
        raise ValueError("No changes from the merge base. Check the target branch.")
    if len(paths) > pr_certificate.MAX_PR_FILES:
        # Match the PR file count more closely by counting a move once.
        moved = git(*diff, "--find-renames", ancestor, head, "--")
        if moved.count("\0") > pr_certificate.MAX_PR_FILES:
            raise ValueError("The GitHub PR file list would be incomplete. Split the change.")
    print(f"Checking {head} against {base} ({target}).")
    required = preview(paths, claims)
    reviews = pr_certificate.check_coverage(
        required, claims, (path.read_text(encoding="utf-8").strip() for path in reports), head)
    digests = set()
    for path in logs:
        with path.open("rb") as stream:
            digests.add(hashlib.file_digest(stream, "sha256").hexdigest())
    for review in reviews:
        if "package" in review and review["log_sha256"] not in digests:
            raise ValueError(f"Missing or mismatched --log for {review['package']}.")
    main = [review for review in reviews if "package" not in review]
    if replay:
        replay_clients(main, head)
    elif main:
        print("Client output not replayed. Use --replay only in a trusted checkout.")
    if clean_head() != head:
        raise ValueError("HEAD changed while checking reports.")
    print("Local file and report checks passed. Review scope, independence and logs before merging.")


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
            preview(args.plan, args.expect)
        else:
            check(args.base, args.report, args.expect, args.log, args.replay)
    except subprocess.CalledProcessError:
        print("Check the repository, base ref and available Git history.", file=sys.stderr)
        return 1
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
