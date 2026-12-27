"""Select independently built Lake projects using the base revision's policy and local Git objects."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple

if __package__:
    from . import retirement
else:
    import retirement


ROOT = "."
KAWA, BRIDGE = retirement.KAWA, retirement.BRIDGE
ALL = frozenset({ROOT, KAWA, BRIDGE})


def paper_config(path):
    directory, _, name = path.rpartition("/")
    if directory.startswith("papers/") and name in retirement.CONFIGS:
        return directory
    return None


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
    if path in {"scripts/ci_scope.py", "scripts/retirement.py", "scripts/ci_project.sh"}:
        return ALL
    if path.startswith(("LeanGeometry/", "test/", "compat/", "examples/", "scripts/",
                        ".agents/", "docs/", "roadmap/")) or path in {
        "LeanGeometry.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
    }:
        return {ROOT}
    # Workflow changes, unrecognised locations and shared settings can affect every project.
    return ALL


class Diff(NamedTuple):
    files: dict[str, str]  # Repository-relative path to Git status letter.
    projects: set[str]
    retirements: dict | None = None
    inactive: frozenset[str] = frozenset()
    merge_files: dict[str, str] | None = None  # Keep PR paths separate from the tested integration.

    @property
    def paper_retirement(self):
        return bool({KAWA, BRIDGE}.intersection(self.retirements or {}))


def git(*args):
    # Read actual commits, even in checkouts with replacement refs. Never
    # silently complete a partial clone while deciding coverage.
    try:
        return subprocess.check_output(
            ["git", "--no-replace-objects", *args], stderr=subprocess.PIPE,
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    except subprocess.CalledProcessError as error:
        raise ValueError(f"Git {args[0]} failed. Check the revision and complete Git history.") from error


def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode("ascii").strip()


def verify_history(*revisions):
    if git("rev-parse", "--is-shallow-repository") != b"false\n":
        raise ValueError("A full Git history is required. Fetch without a shallow boundary.")
    for sha in revisions:
        if not re.fullmatch("[0-9a-f]{40}", sha) or commit(sha) != sha:
            raise ValueError("Expected a full commit SHA for each revision.")
    # A path-only diff can succeed with missing blobs or missing ancestors.
    git("rev-list", "--quiet", "--objects", "--missing=error", *revisions, "--")


RAW = re.compile(rb":([0-7]{6}) ([0-7]{6}) ([a-f0-9]{40}) ([a-f0-9]{40}) ([ADMT])")
MODES = {b"000000", b"100644", b"100755", b"120000", b"160000"}


def parse_diff(raw):
    """Read every header and path before deciding whether a shortcut is safe."""
    fields = raw.split(b"\0")
    if fields.pop() or len(fields) % 2:
        raise ValueError("Incomplete NUL-delimited Git diff.")
    files, selected = {}, set()
    for header, name in zip(fields[::2], fields[1::2], strict=True):
        match = RAW.fullmatch(header)
        path = os.fsdecode(name)
        if not match or not path or path in files:
            raise ValueError("Malformed or duplicate Git diff record.")
        old, new, before, after, status = match.groups()
        if (old not in MODES or new not in MODES
                or (old == b"000000") != (status == b"A")
                or (new == b"000000") != (status == b"D")
                or (status in {b"T", b"M"} and (old[:3] != new[:3]) != (status == b"T"))
                or (before == b"0" * 40) != (status == b"A")
                or (after == b"0" * 40) != (status == b"D")):
            raise ValueError("Inconsistent Git diff modes, objects or status.")
        files[path] = status.decode("ascii")
        if status == b"T" or {old, new} - {b"000000", b"100644"}:
            selected.update(ALL)
        else:
            selected.update(projects(path))
    # Empty merge deltas and unusual modes never qualify for a prose shortcut.
    return Diff(files, selected if files else set(ALL))


def changes(start, end):
    # Independent of cwd, diff.relative, rename heuristics and path quoting.
    # Deleting and adding a path charges both sides of a move to their owners.
    options = ("-z", "--no-relative", "--no-renames", "--no-ext-diff", "--no-textconv",
               "--no-color", "--ignore-submodules=none", start, end, "--")
    diff = parse_diff(git("diff", "--raw", "--no-abbrev", *options))
    # Also detect a stream cut short exactly between complete records.
    names = git("diff", "--name-only", *options)
    if names != b"".join(os.fsencode(path) + b"\0" for path in diff.files):
        raise ValueError("Incomplete Git diff. Raw records and path list disagree.")
    return diff


def plan(start, end):
    diff = changes(start, end)
    before, after = retirement.Tree(git, start), retirement.Tree(git, end)
    retired = retirement.transitions(before, after)
    inactive = frozenset(after.registry)
    new = {p for path, status in diff.files.items()
           if status != "D" and (p := paper_config(path))} - ALL
    if new or retired:
        selected = (ALL - inactive) | new
    else:
        selected = diff.projects - inactive
        if diff.projects & inactive:
            selected.add(ROOT)
    return Diff(diff.files, set(selected), retired, inactive)


def proposed_changes(base, head, *, merge=None):
    """Use the same PR paths locally and in both CI jobs."""
    if merge is None:
        verify_history(base, head)
    else:
        verify_history(base, head, merge)
        parents = git("rev-list", "--parents", "-1", merge).decode("ascii").split()
        if parents != [merge, base, head]:
            raise ValueError("Test merge must have exactly the expected base and head as ordered parents.")
    ancestors = git("merge-base", "--all", base, head).decode("ascii").splitlines()
    if len(ancestors) != 1 or not re.fullmatch("[a-f0-9]{40}", ancestors[0]):
        raise ValueError("Expected exactly one merge base for this PR.")
    proposed = plan(ancestors[0], head)
    if not proposed.files:
        raise ValueError("No changes from the merge base. Check the target branch.")
    if merge is None:
        return proposed
    # Evidence follows the PR. Builds also cover the actual integration result.
    merged = plan(base, merge)
    if proposed.retirements != merged.retirements or proposed.inactive != merged.inactive:
        raise ValueError("PR and test merge disagree about package retirement. Refresh the head.")
    retirement.verify_integration(git, head, merge, proposed.retirements)
    return proposed._replace(projects=proposed.projects | merged.projects, merge_files=merged.files)


def selection(event, base, sha, head):
    """Derive live projects and the one-time paper comparison from the same Git plan."""
    if event == "pull_request":
        if not (base and head and sha) or commit("HEAD") != sha:
            raise ValueError("PR checkout does not match the tested merge.")
        diff = proposed_changes(base, head, merge=sha)
        selected = diff.projects
    # Pushes can lack a usable previous tip. Never omit builds in that case.
    elif event == "push" and sha and re.fullmatch("[0-9a-f]{40}", sha):
        if commit("HEAD") != sha:
            raise ValueError("Push checkout does not match the tested revision.")
        try:
            verify_history(base or "", sha)
        except ValueError:
            verify_history(sha)
            # This is already a trusted main tip. Rebuild every active project.
            return ALL - retirement.deployed(git, sha).keys(), True
        diff = plan(base, sha)
        selected = diff.projects
        if commit(sha + "^1") != base:
            selected = (ALL - diff.inactive) | selected
    else:
        return ALL, True
    return selected, diff.paper_retirement


def scope(event, base, sha, head):
    return selection(event, base, sha, head)[0]


def audit_current(sha):
    """Use the deployed auditor once for each current inventory on the unprivileged runner."""
    tree = retirement.Tree(git, sha)
    vendors = tree.json("docs/upstreams.json")["vendored"]
    maintained = {k: v["maintained"] for k, v in vendors.items() if v["status"] == "adopted"}
    # The validated retirement registry is append-only. Additional modules may change.
    for owner in retirement.ADAPTERS:
        slug = retirement.SUCCESSORS[owner][0].removeprefix("external/")
        if not set(tree.registry[owner]["modules"]) <= set(maintained.get(slug, ())):
            raise ValueError(f"Incomplete external audit for {owner}.")
    modules = sorted(m for names in maintained.values() for m in names)
    if (not modules or len(set(modules)) != len(modules)
            or not all(re.fullmatch(r"[A-Za-z_][\w']*(?:\.[\w']+)*", m) for m in modules)):
        raise ValueError("Expected distinct external audit targets.")
    auditor = Path(__file__).with_name("LibraryAxioms.lean")
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", auditor]
    subprocess.run(["lake", "build", "--wfail", *("+" + m for m in modules)], check=True)
    subprocess.run(command, check=True)
    output = subprocess.check_output([*command, "--external", *modules], text=True)
    print(output, end="", flush=True)
    subprocess.run([sys.executable, "-B", "scripts/check_external.py", "--built-audit"],
                   input=output, text=True, check=True)


def verify_replacements(event, base, sha, head):
    """Run the four migration phases once per actual transition on this revision."""
    if commit("HEAD") != sha:
        raise ValueError("Replacement checkout does not match the tested revision.")
    if event == "pull_request":
        diff = proposed_changes(base, head, merge=sha)
    elif event == "push":
        verify_history(sha)
        try:
            verify_history(base, sha)
        except (TypeError, ValueError):
            # Without a predecessor we cannot rule out a new transition.
            retirement.run(retirement.deployed(git, sha))
            return
        diff = plan(base, sha)
    else:
        raise ValueError("Unknown replacement build event.")
    if diff.retirements:
        retirement.run(diff.retirements)
    return diff


if __name__ == "__main__":
    try:
        event = (os.getenv("GITHUB_EVENT_NAME"), os.getenv("BASE_SHA"),
                 os.getenv("GITHUB_SHA"), os.getenv("PR_HEAD"))
        if sys.argv[1:] == ["--verify-replacements"]:
            diff = verify_replacements(*event)
            if diff is not None and not diff.paper_retirement:
                audit_current(event[2])
            sys.exit(0)
        selected, paper_retirement = selection(*event)
    except ValueError as error:
        sys.exit(f"Cannot verify CI scope. {error}")
    if output := os.getenv("GITHUB_OUTPUT"):
        with open(output, "a") as stream:
            print("paper_retirement=" + str(paper_retirement).lower(), file=stream)
    print(json.dumps(sorted(selected), separators=(",", ":")))
