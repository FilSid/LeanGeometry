"""Offline check of a P8 push rehearsal. Run a reviewed copy outside Actions.

Save the GitHub REST response for actions/runs/ID in run.json and
actions/runs/ID/attempts/N/jobs in jobs.json. Download each complete job
log via actions/jobs/JOB/logs or the GitHub connector to JOB.log and
record its original SHA-256 in SHA256SUMS at acquisition. Use independently
checked values for the arguments, including the reviewed workflow digest.
This verifies consistency, not authenticity of downloaded inputs or proofs.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import textwrap

REPO = "FilSid/LeanGeometry"
BRANCH = "refactor/p7-upstreams"
WORKFLOW = ".github/workflows/p8-rehearsal.yml"
PROJECTS = (".", "papers/Tosatti-KAWA", "papers/Tosatti-KAWA/QinBridge")
POLICY = "P8 deployed scope"
ROOT = "P8 candidate root"
PAPERS = "P8 candidate papers"
BUILD = "Install Lean for joint verification"
STEPS = {POLICY: "Verify main and plan from Git objects",
         ROOT: "Root and replacement audits",
         PAPERS: "KAWA then QinBridge and kernel replay"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args])


def check_log(raw, outputs, commands, **env):
    lines = re.sub(r"(?m)^\d{4}-\d\d-\d\dT[\d:.]+Z ", "", raw.decode("utf-8-sig"))
    lines = re.sub(r"\x1b\[[0-9;]*m", "", lines).splitlines()
    require(lines and lines[0].startswith("Current runner version: ") and
            "Cleaning up orphan processes" in lines, "Incomplete runner log")
    start = lines.index("##[group]GITHUB_TOKEN Permissions") + 1
    permissions = lines[start:lines.index("##[endgroup]", start)]
    require(sorted(permissions) == ["Contents: read", "Metadata: read"], "Unexpected permissions")
    for key, value in env.items():
        actual = {line.strip() for line in lines if line.startswith(f"  {key}: ")}
        require(actual == {f"{key}: {value}"}, f"Unexpected {key} in job")
    clean = "\n".join(lines)
    for command in commands:
        require(command in clean, "Missing command in runner log")
    for value in outputs:
        require(lines.count(value) == 1, f"Expected one output line {value!r}")


def check(args, directory):
    run = json.loads((directory / "run.json").read_bytes())
    jobs = json.loads((directory / "jobs.json").read_bytes())
    require(args.main != args.head, "Policy must be independent of the candidate")
    for revision in (args.main, args.head):
        require(re.fullmatch("[a-f0-9]{40}", revision), "Expected a full commit ID")
    require(run["id"] == args.run and run["run_attempt"] == args.attempt
            and run["path"] == WORKFLOW and run["event"] == "push"
            and run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO
            and run["head_branch"] == BRANCH, "Unexpected rehearsal or attempt")
    require(jobs["total_count"] == len(jobs["jobs"]) == len(STEPS)
            and {j["name"] for j in jobs["jobs"]} == STEPS.keys()
            and len({j["id"] for j in jobs["jobs"]}) == len(STEPS), "Unexpected or missing job")
    for item in [run, *jobs["jobs"]]:
        require(item["head_sha"] == args.head and item["run_attempt"] == args.attempt
                and item["status"] == "completed" and item["conclusion"] == "success",
                "Wrong revision, mixed attempts or failed verification")

    prefix = "[p8:w3] " if args.mode == "smoke" else "[p8:joint] "
    require(git("show", "-s", "--format=%s", args.head).decode().lower().startswith(prefix),
            "Wrong rehearsal mode at the requested revision")
    workflow = git("cat-file", "blob", f"{args.head}:{WORKFLOW}")
    require(sha(workflow) == args.workflow_sha256 and
            f"  POLICY_SHA: {args.main}" in workflow.decode().splitlines(), "Unreviewed workflow or main")
    blocks = [textwrap.dedent(b).strip() for b in
              re.findall(r"(?m)^        run: \|\n((?:          .*\n)+)", workflow.decode())]
    require(len(blocks) == 5, "Recheck the rehearsal commands")
    tree = git("rev-parse", f"{args.head}^{{tree}}").decode().strip()
    count = git("diff", "--no-renames", "--name-only", "-z", f"{args.main}...{args.head}", "--").count(b"\0")
    pins = [f"{sha(git('cat-file', 'blob', args.head + ':' + path.removeprefix('./')))}  {path}"
            for p in PROJECTS for path in (f"{p}/lakefile.toml", f"{p}/lake-manifest.json", f"{p}/lean-toolchain")]
    run_id = f"{args.run}/{args.attempt}"
    sums = (directory / "SHA256SUMS").read_text().splitlines()
    for job in jobs["jobs"]:
        name = job["name"]
        require(job["run_id"] == args.run and type(job["id"]) is int, "Unexpected job identity")
        log = directory / f"{job['id']}.log"
        raw = log.read_bytes()
        require(sums.count(f"{sha(raw)}  {log.name}") == 1, f"Damaged or unrecorded log {log.name}")
        steps = {step["name"]: step["conclusion"] for step in job["steps"]}
        require(len(steps) == len(job["steps"]) and steps.get("Complete job") == "success"
                and all(v in {"skipped", "success"} for v in steps.values())
                and all(s["status"] == "completed" for s in job["steps"]), "Incomplete steps")
        env = dict(POLICY_SHA=args.main, MODE=args.mode)
        if name == POLICY:
            expected = {STEPS[name]: "success"}
            commands = [blocks[0]]
            outputs = ["Projects: " + " ".join(PROJECTS), f"Changed paths: {count}",
                       f"P8 policy {run_id} {args.main} {args.head} {tree}"]
        else:
            active = "success" if args.mode == "joint" else "skipped"
            expected = {"Check isolation and pins": "success", "Record the checked tree": "success",
                        BUILD: active, STEPS[ROOT]: "skipped", STEPS[PAPERS]: "skipped"}
            expected[STEPS[name]] = active
            commands = [blocks[1], blocks[4]]
            if args.mode == "joint":
                commands.append(blocks[2 if name == ROOT else 3])
            part = name.split()[-1]
            env.update(PART=part, TREE=tree)
            outputs = [*pins, f"P8 verified {run_id} {args.mode} {part} {args.head} {tree}"]
        require(expected.items() <= steps.items(), f"Unexpected execution in {name}")
        outputs.extend(["  fetch-depth: 0", "  persist-credentials: false"])
        checkout = args.main if name == POLICY else args.head
        commands.append("[command]/usr/bin/git log -1 --format=%H\n" + checkout)
        check_log(raw, outputs, commands, **env)
    print(f"Checked P8 {args.mode} run {run_id} at {args.head}, tree {tree}. No PR verdict.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    for key in ("run", "attempt"):
        parser.add_argument("--" + key, type=int, required=True)
    for key in ("main", "head", "workflow-sha256"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--mode", required=True, choices=["smoke", "joint"])
    options = parser.parse_args()
    try:
        check(options, options.directory)
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Cannot confirm hosted rehearsal. Check run, attempt and complete logs. {error}")
