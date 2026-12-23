"""Select independently built Lake projects using the base revision's policy and local Git objects."""

import json
import os
import re
import subprocess


ROOT = "."
KAWA = "papers/Tosatti-KAWA"
BRIDGE = KAWA + "/QinBridge"
ALL = frozenset({ROOT, KAWA, BRIDGE})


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


def projects(path):
    """Build consumers of a library change, but keep client-only edits local."""
    if prose(path) or path in {KAWA + "/README.md", BRIDGE + "/README.md"}:
        return set()
    if client := paper_client(path):
        return {client}
    if path == KAWA + "/KAWATest.lean" or path in {
        KAWA + "/docs/axioms.tsv", KAWA + "/docs/edges.tsv",
    }:
        return {KAWA}
    if path.startswith(BRIDGE + "/") or path in {
        KAWA + "/docs/qin-axioms.tsv", KAWA + "/docs/qin-edges.tsv",
    }:
        return {BRIDGE}
    if path.startswith(KAWA + "/"):
        # QinBridge imports both parent libraries and runs the parent check.py.
        return {KAWA, BRIDGE}
    if path in {"scripts/ci_scope.py", "scripts/ci_project.sh"}:
        return ALL
    if path.startswith(("LeanGeometry/", "test/", "compat/", "examples/", "scripts/",
                        ".agents/", "docs/", "roadmap/")) or path in {
        "LeanGeometry.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
    }:
        return {ROOT}
    # Workflow changes, unrecognised locations and shared settings can affect every project.
    return ALL


def changed_projects(base, tip, *, merge_base=False):
    # NUL separates arbitrary paths. A rename includes the old path as a deletion.
    # A PR may lag the base branch. Compare its own edits from the fork point.
    options = ["--merge-base"] if merge_base else []
    changes = subprocess.check_output([
        "git", "diff", "--raw", "-z", "--no-renames", "--no-ext-diff",
        "--ignore-submodules=none", *options, base, tip, "--",
    ]).split(b"\0")
    if len(changes) < 3 or changes.pop() or len(changes) % 2:
        return ALL
    result = set()
    for header, path in zip(changes[::2], changes[1::2]):
        old, new, _, _, status = header.split()
        if (old, new, status) not in {
            (b":000000", b"100644", b"A"), (b":100644", b"000000", b"D"),
            (b":100644", b"100644", b"M"),
        }:
            return ALL
        result.update(projects(os.fsdecode(path)))
    return result


def scope(event, base, sha, head):
    # Verify the actual checkout, including both parents of a proposed merge.
    if not base or not sha or event not in {"push", "pull_request"}:
        return ALL
    if event == "pull_request" and not head:
        return ALL
    try:
        rev = subprocess.check_output(["git", "rev-list", "--parents", "-1", "HEAD"],
                                      text=True).split()
        if rev[:2] != [sha, base]:
            return ALL
        if event == "pull_request":
            if rev[2:] != [head]:
                return ALL
            proposed = changed_projects(base, head, merge_base=True)
            return proposed.union(changed_projects(base, sha))
        return changed_projects(base, sha)
    except (ValueError, subprocess.CalledProcessError):
        return ALL


if __name__ == "__main__":
    selected = scope(os.getenv("GITHUB_EVENT_NAME"), os.getenv("BASE_SHA"),
                     os.getenv("GITHUB_SHA"), os.getenv("PR_HEAD"))
    print(json.dumps(sorted(selected), separators=(",", ":")))
