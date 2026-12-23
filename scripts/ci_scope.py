"""Identify text-only CI runs using the base revision's policy and local Git objects."""

import os
import re
import subprocess


KAWA = "papers/Tosatti-KAWA"
BRIDGE = KAWA + "/QinBridge"


def paper_client(path):
    """The paper's check.py feeds these files to Lean on stdin."""
    directory, _, name = path.rpartition("/")
    if name.endswith(".txt"):
        if directory in {KAWA + "/checks", KAWA + "/review"}:
            return KAWA
        if directory in {BRIDGE + "/checks", BRIDGE + "/review"}:
            return BRIDGE
    return None


def prose(path):
    # The knowledge map promises usable Lean imports. New locations get full CI.
    return path in {
        "README.md", "AGENTS.md", "CLAUDE.md", "CONTRIBUTING.md",
        ".github/PULL_REQUEST_TEMPLATE.md", ".github/copilot-instructions.md",
    } or (path != "docs/knowledge-map.md" and
          re.fullmatch(r"(docs|roadmap)/[A-Za-z0-9_.-]+\.md", path) is not None)


def only_prose(base, tip, *, merge_base=False):
    # NUL separates arbitrary paths. A rename includes the old path as a deletion.
    # A PR may lag the base branch. Compare its own edits from the fork point.
    options = ["--merge-base"] if merge_base else []
    changes = subprocess.check_output([
        "git", "diff", "--raw", "-z", "--no-renames", "--no-ext-diff",
        "--ignore-submodules=none", *options, base, tip, "--",
    ]).split(b"\0")
    if len(changes) < 3 or changes.pop() or len(changes) % 2:
        return False
    for header, path in zip(changes[::2], changes[1::2]):
        old, new, _, _, status = header.split()
        if (old, new, status) not in {
            (b":000000", b"100644", b"A"), (b":100644", b"000000", b"D"),
            (b":100644", b"100644", b"M"),
        } or not prose(os.fsdecode(path)):
            return False
    return True


def scope(event, base, sha, head):
    # Verify the actual checkout, including both parents of a proposed merge.
    if not base or not sha or event not in {"push", "pull_request"}:
        return "full"
    if event == "pull_request" and not head:
        return "full"
    try:
        rev = subprocess.check_output(["git", "rev-list", "--parents", "-1", "HEAD"],
                                      text=True).split()
        if rev[:2] != [sha, base]:
            return "full"
        if event == "pull_request":
            if rev[2:] != [head] or not only_prose(base, head, merge_base=True):
                return "full"
        return "docs" if only_prose(base, sha) else "full"
    except (ValueError, subprocess.CalledProcessError):
        return "full"


if __name__ == "__main__":
    print(scope(os.getenv("GITHUB_EVENT_NAME"), os.getenv("BASE_SHA"),
                os.getenv("GITHUB_SHA"), os.getenv("PR_HEAD")))
