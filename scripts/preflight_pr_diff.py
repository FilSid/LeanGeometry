"""Compare trusted local readers on one cumulative PR diff. No hosted checks or Lean runs.

Run with python3 -I from a full repository containing both revisions. Only
name reviewed worktrees as readers. The compared refs are data, never code.
"""

import argparse
from collections import Counter
from contextlib import chdir
from functools import partial
import hashlib
import importlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time


def git(*args, cwd=None):
    result = subprocess.run(["git", *args], cwd=cwd, capture_output=True)
    if result.returncode:
        detail = result.stderr.decode(errors="replace").strip()
        if args[0] == "merge-tree":
            detail = "Could not produce a clean local merge."
        raise ValueError(f"git {args[0]} failed. {detail}")
    return result.stdout


def commit(ref, cwd):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}",
               cwd=cwd).decode("ascii").strip()


def load_reader(worktree, expected=None):
    """Import only known files whose bytes match the explicitly trusted checkout."""
    if git("rev-parse", "--show-toplevel", cwd=worktree) != os.fsencode(worktree) + b"\n":
        raise ValueError("Name the root of a trusted worktree.")
    revision = commit("HEAD", worktree)
    if expected and revision != expected:
        raise ValueError("Trusted base checkout must be at the requested base.")
    package = Path(tempfile.mkdtemp(prefix="reader_", dir=Path.cwd()))
    (package / "__init__.py").touch()
    modules = ["acceptance", "ci_scope", "package_evidence", "pr_certificate"]
    if git("ls-tree", revision, "--", "scripts/retirement.py", cwd=worktree):
        modules.append("retirement")
    for module in modules:
        name = f"scripts/{module}.py"
        path = worktree / name
        source = git("cat-file", "blob", f"{revision}:{name}", cwd=worktree)
        if path.is_symlink() or path.parent.is_symlink() or path.read_bytes() != source:
            raise ValueError(f"Expected a clean trusted reader at {path}.")
        (package / path.name).write_bytes(source)
    sys.path.insert(0, str(package.parent))
    try:
        return revision, importlib.import_module(package.name + ".pr_certificate")
    finally:
        sys.path.pop(0)


def local_merge(objects, base, head):
    # The throwaway repository can read the source objects. Even a conflicted
    # merge writes nothing back to the source Git database, refs or worktree.
    git("init", "--quiet", "--bare", "--template=", "--object-format=sha1")
    Path("objects/info/alternates").write_bytes(objects)
    git("rev-list", "--quiet", "--objects", "--missing=error", base, head, "--")
    ancestors = git("merge-base", "--all", base, head).decode("ascii").splitlines()
    if len(ancestors) != 1 or ancestors[0] == head:
        raise ValueError("Expected a single merge base and a nonempty proposal.")
    tree = git("merge-tree", "--write-tree", base, head).decode("ascii").strip()
    merge = git("commit-tree", tree, "-p", base, "-p", head, "-m",
                "Local PR preflight only").decode("ascii").strip()
    return ancestors[0], tree, merge


def require_rejection(reason, check, *args):
    try:
        check(*args)
    except ValueError as error:
        if reason not in str(error):
            raise ValueError(f"Unexpected rejection when omitting {reason}: {error}") from error
    else:
        raise ValueError(f"Failed to reject missing evidence for {reason}.")


def check_logs(records, digests):
    for path, record in records.items():
        if "package" not in record and path in digests:
            raise ValueError(f"Expected a package report at {path}.")
        if "package" in record and record["log_sha256"] != digests.get(path):
            raise ValueError(f"Missing or mismatched log for {record['package']}.")


def check_evidence(reader, diff, required, head, claims, reports, digests):
    entries = getattr(diff, "retirements", None) or {}
    coverage = reader.check_coverage
    if hasattr(diff, "inactive"):
        coverage = partial(coverage, retirements=entries, inactive=diff.inactive)
    reviews = coverage(required, claims, reports.values(), head)
    records = dict(zip(reports, reviews, strict=True))
    check_logs(records, digests)
    bound = reader.package_evidence.log_entries(entries) if entries else {}
    audits = {}
    for path, record in records.items():
        if record.get("package") in bound:
            data = path.with_suffix(".log").read_bytes()
            if hashlib.sha256(data).hexdigest() != record["log_sha256"]:
                raise ValueError("Retirement log changed while checking.")
            package = record["package"]
            audits[package] = reader.package_evidence.check_log(data, record, bound[package])
    # Older deployed readers validate the same logs but do not return physical pairs.
    check_providers = getattr(reader.package_evidence, "check_providers", None) if entries else None
    if check_providers:
        check_providers(entries, reviews, audits)
    keys = {p: list(reader.claim_keys(r)) for p, r in records.items() if "package" not in r}
    if set(claims) != set().union(*keys.values()) or len(set(claims)) != len(claims):
        raise ValueError("Expected one entry in claims.txt for every certified target.")

    # A target may have several certificates. Report individually redundant
    # records without assuming that removing them all at once would be safe.
    scopes = {p: r.get("package", "main") for p, r in records.items()}
    scope_counts = Counter(scopes.values())
    claim_counts = Counter(k for names in keys.values() for k in names)
    rejected, redundant = [], []
    for path, scope in scopes.items():
        name = str(path.relative_to(path.parent.parent))
        rest = [report for p, report in reports.items() if p != path]
        if scope in required and scope_counts[scope] == 1:
            reason = scope
        else:
            reason = next((k for k in keys.get(path, ()) if claim_counts[k] == 1), None)
        if reason:
            require_rejection(reason, coverage, required, claims, rest, head)
            rejected.append(name)
        else:
            # A second import can cover a name but miss its other defining module.
            try:
                remaining = coverage(required, claims, rest, head)
                if check_providers:
                    check_providers(entries, remaining, audits)
            except ValueError as error:
                # Even the deployed reader rejects loss of a whole owner's provider.
                if scope != "main" or not entries or not str(error).startswith((
                        "Missing replacement claims or providers for ", "Replacement provider mismatch for ")):
                    raise
                rejected.append(name)
            else:
                redundant.append(name)

    # Remove one scope at a time. For an individual claim, ask only about
    # that claim so other claims sharing a certificate cannot mask a failure.
    for scope in sorted(required):
        rest = [reports[p] for p, owner in scopes.items() if owner != scope]
        require_rejection(scope, coverage, required, claims, rest, head)
    if "main" in required:
        require_rejection("Claim:", coverage, required, [], reports.values(), head)
    for claim in claims:
        rest = [reports[p] for p, names in keys.items() if claim not in names]
        require_rejection(claim, reader.check_coverage, set(), [claim], rest, head)
    for path in digests:
        rest = {p: d for p, d in digests.items() if p != path}
        require_rejection(records[path]["package"], check_logs, records, rest)
    return dict(reports=len(records), claims=len(claims), logs=len(digests),
                individually_redundant_reports=redundant,
                rejected_omissions=dict(scopes=sorted(required), reports=rejected, claim_coverage=len(claims),
                                        logs=len(digests), empty_claim_list="main" in required))


def read_evidence(directory):
    claims = (directory / "claims.txt").read_text(encoding="utf-8").splitlines()
    certificates = sorted((directory / "certificates").glob("*.md"))
    packages = sorted((directory / "packages").glob("*.md"))
    reports = {p: p.read_text(encoding="utf-8").strip() for p in certificates + packages}
    digests = {}
    for path in packages:
        if not path.with_suffix(".log").is_file():
            continue
        with path.with_suffix(".log").open("rb") as stream:
            digests[path] = hashlib.file_digest(stream, "sha256").hexdigest()
    return claims, reports, digests


def compare(args):
    if git("rev-parse", "--is-shallow-repository") != b"false\n":
        raise ValueError("A full Git history is required.")
    source = Path.cwd()
    base, head = commit(args.base, source), commit(args.head, source)
    objects = git("rev-parse", "--path-format=absolute", "--git-path", "objects")
    if objects.count(b"\n") != 1:
        raise ValueError("Expected one object directory.")
    evidence = read_evidence(args.evidence.resolve()) if args.evidence else None
    readers = [args.trusted_base.resolve(), *(p.resolve() for p in args.trusted_reader)]
    results = []
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        ancestor, tree, merge = local_merge(objects, base, head)
        raw = git("diff", "--name-status", "--no-renames", "-z", ancestor, head, "--")
        for index, worktree in enumerate(readers):
            result = dict(worktree=str(worktree), role="candidate" if index else "base")
            results.append(result)
            try:
                revision, reader = load_reader(worktree, None if index else base)
                result["revision"] = revision
                # Show both original path selections even if a transition
                # subsequently fails. Only the validated union can be scheduled.
                raw_pr = reader.ci_scope.changes(ancestor, head)
                raw_merge = reader.ci_scope.changes(base, merge)
                result["raw_pr"] = dict(paths=len(raw_pr.files), projects=sorted(raw_pr.projects),
                                        scopes=sorted(reader.required_scopes(raw_pr.files)))
                result["raw_merge"] = dict(paths=len(raw_merge.files), projects=sorted(raw_merge.projects))
                del raw_pr, raw_merge
                diff = reader.ci_scope.proposed_changes(base, head, merge=merge)
                if b"".join(status.encode() + b"\0" + os.fsencode(p) + b"\0"
                            for p, status in diff.files.items()) != raw:
                    raise ValueError("Reader disagrees with the complete Git name/status diff.")
                result["projects"] = sorted(diff.projects)
                if hasattr(diff, "retirements"):
                    result["retirements"] = sorted(diff.retirements or {})
                    required = reader.evidence_scopes(diff)
                else:
                    required = reader.required_scopes(diff.files)
                result["scopes"] = sorted(required)
                if evidence:
                    result["evidence"] = check_evidence(reader, diff, required, head, *evidence)
                if commit("HEAD", worktree) != revision:
                    raise ValueError("Reader checkout changed during preflight.")
                result["status"] = "evidence checked" if evidence else "scope only"
            except (AttributeError, ImportError, OSError, SyntaxError, TypeError, ValueError) as error:
                result.update(status="rejected", reason=str(error))
        disk = sum(p.stat().st_blocks * 512 for p in [Path("."), *Path(".").rglob("*")])
    if (commit(args.base, source), commit(args.head, source)) != (base, head):
        raise ValueError("Input refs changed during preflight.")
    return dict(mode="local offline preflight only", base=base, head=head, merge_base=ancestor,
                local_merge=merge, tree=tree, paths=raw.count(b"\0") // 2,
                name_status_sha256=hashlib.sha256(raw).hexdigest(), readers=results,
                scratch_bytes_before_cleanup=disk)


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="local ref for the intended target")
    parser.add_argument("--head", required=True, help="local ref for the full proposal")
    parser.add_argument("--trusted-base", required=True, type=Path, help="reviewed base checkout")
    parser.add_argument("--trusted-reader", required=True, type=Path, action="append",
                        help="reviewed comparison checkout, repeat for additional readers")
    parser.add_argument("--evidence", type=Path,
                        help="directory with claims.txt, certificates/*.md and packages/*.{md,log}")
    args = parser.parse_args()
    for key in list(os.environ):
        if key.startswith("GIT_"):
            del os.environ[key]
    os.environ.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                      GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="")
    for role in ("AUTHOR", "COMMITTER"):
        os.environ[f"GIT_{role}_NAME"] = "Local preflight"
        os.environ[f"GIT_{role}_EMAIL"] = "preflight@localhost"
        os.environ[f"GIT_{role}_DATE"] = "2000-01-01T00:00:00Z"
    try:
        result = compare(args)
    except (OSError, ValueError) as error:
        sys.exit(f"Local preflight failed. {error}")
    result.update(seconds=round(time.monotonic() - start, 3),
                  peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(json.dumps(result, indent=2))
    return int(any(r["status"] == "rejected" for r in result["readers"]))


if __name__ == "__main__":
    sys.exit(main())
