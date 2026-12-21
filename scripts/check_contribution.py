"""Preview evidence for proposed files or check local reports before opening a PR."""

import argparse
from pathlib import Path, PurePosixPath, PureWindowsPath
import subprocess
import sys

if __package__:
    from . import pr_certificate
else:
    import pr_certificate


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def preview(paths):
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
    print("Check docs/acceptance.md and verify that each new module enters the build and audit.")
    return scopes


def clean_head():
    if git("status", "--porcelain", "--untracked-files=all"):
        raise ValueError("Review the working tree first. Use --plan for uncommitted work.")
    return git("rev-parse", "HEAD").strip()


def check(base, reports):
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
    required = preview(paths)
    for path in reports:
        scope = pr_certificate.scope_of(path.read_text(encoding="utf-8").strip(), head)
        required.discard(scope)
    if required:
        raise ValueError("Missing current evidence for " + ", ".join(sorted(required)))
    if clean_head() != head:
        raise ValueError("HEAD changed while checking reports.")
    print("Local file and report checks passed. PR links, CI and maintainer review remain.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--plan", nargs="+", metavar="PATH", help="proposed repository files")
    action.add_argument("--base", metavar="REF", help="local ref for the intended upstream base")
    parser.add_argument("--report", action="append", default=[], type=Path,
                        help="one certificate comment saved locally, repeat for each")
    args = parser.parse_args()
    if args.plan and args.report:
        parser.error("Use --base to check reports.")
    try:
        if args.plan:
            if any(Path(p).is_dir() for p in args.plan):
                parser.error("List individual proposed files, not directories.")
            preview(args.plan)
        else:
            check(args.base, args.report)
    except subprocess.CalledProcessError:
        print("Check the repository, base ref and available Git history.", file=sys.stderr)
        return 1
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
