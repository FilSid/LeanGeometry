"""Render an offline comparison of source steps and compiled Lean theorems.

Run from the project root with Python 3.11 or later. See examples/proof-view.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
from textwrap import dedent
from urllib.parse import urlsplit

if __package__:
    from . import acceptance
else:
    import acceptance

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+")
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
MARK = "===public-client==="


def run(*args, source=None):
    proc = subprocess.run(args, cwd=ROOT, input=source, capture_output=True, text=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    return proc.stdout


def validate(case):
    # The imported code must belong to a trusted checkout. Only names from
    # the note enter the public client, never prose, commands or graph text.
    for key in ("title", "claim", "reference", "scope", "module", "source", "roadmap", "test"):
        if not isinstance(case[key], str) or not case[key].strip():
            raise ValueError(f"Missing {key}")
    if "idea" in case and not isinstance(case["idea"], str):
        raise ValueError("The optional idea must be a sentence")
    module = case["module"]
    if not NAME.fullmatch(module) or not module.startswith("LeanGeometry."):
        raise ValueError("Expected a LeanGeometry module")
    if not ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file():
        raise ValueError("Unknown local module")
    source = urlsplit(case["source"])
    if source.scheme != "https" or not source.hostname:
        raise ValueError("Expected an HTTPS reference")
    for key in ("test", "roadmap"):
        path = Path(case[key].split("#")[0])
        if path.is_absolute() or ".." in path.parts or not (ROOT / path).is_file():
            raise ValueError(f"Unknown local {key}")
    if not re.fullmatch(r"test/(?:\w+/)*\w+\.lean", case["test"]):
        raise ValueError("Expected a Lean test")
    for step in case["steps"]:
        if not all(isinstance(step[k], str) and step[k].strip()
                   for k in ("title", "argument", "comparison")):
            raise ValueError("Each source step needs a title, argument and comparison")
        if not isinstance(step["lean"], list) or not isinstance(step.get("nodes", []), list):
            raise ValueError("Expected arrays of names and node IDs")
    names = [name for step in case["steps"] for name in step["lean"]]
    if not names:
        raise ValueError("Link at least one theorem")
    if set(names).intersection(case.get("compare", [])):
        raise ValueError("Comparison theorems must be distinct from mapped theorems")
    names += case.get("compare", [])
    if any(not NAME.fullmatch(name) for name in names):
        raise ValueError("Expected fully qualified Lean names")
    return list(dict.fromkeys(names))


def source_nodes(case, graph):
    """Read an already exported topology. Never infer approval or completion."""
    requested = {node for step in case["steps"] for node in step.get("nodes", [])}
    if not requested and graph is None and "graph_sha256" not in case:
        return []
    if graph is None or not requested or hashlib.sha256(graph).hexdigest() != case.get("graph_sha256"):
        raise ValueError("Expected the exact linked graph export and node IDs")
    data = json.loads(graph)
    if data["topology_review_queue"] or data["uncovered_nodes"] or data["outside_root_closure"]:
        raise ValueError("Resolve graph review and coverage before linking")
    nodes = {n["id"]: n for n in data["nodes"]}
    if len(nodes) != len(data["nodes"]) or not requested <= nodes.keys():
        raise ValueError("Ambiguous or missing source node")
    if not set(data["source_gaps"]) <= nodes.keys():
        raise ValueError("Unknown source gap")
    for node in nodes.values():
        if node["topology_status"] != "REVIEWED":
            raise ValueError("Unreviewed node")
        if not all(isinstance(node[k], list) for k in ("deps", "routes")):
            raise ValueError("Expected separate lists of edges and alternatives")
        if not set(node["deps"] + node["routes"]) <= nodes.keys():
            raise ValueError("Dangling source edge")
        node["gap"] = node["id"] in data["source_gaps"]
    return list(nodes.values())


def inspect(module, names):
    # Printing through the advertised import separately prevents the private
    # environment used to read proof terms from widening the public API.
    client = f"module\nimport {module}\n" + "".join(
        f'#eval IO.println "{MARK}"\n#print sig {name}\n#print axioms {name}\n'
        for name in names
    )
    printed = run("lake", "env", "lean", *FLAGS, "--stdin", source=client)
    sections = printed.split(MARK)[1:]
    raw = run("lake", "env", "lean", *FLAGS, "--run", "scripts/ProofDependencies.lean",
              module, *names)
    result = {}
    for name, section, line in zip(names, sections, raw.splitlines(), strict=True):
        row = json.loads(line)
        signature, sep, axioms = section.strip().partition(f"\n'{name}' ")
        if row["name"] != name or not signature.startswith("theorem " + name) or not sep:
            raise ValueError(f"Unexpected client output for {name}")
        owner = row["module"]
        if owner.startswith("LeanGeometry.") and NAME.fullmatch(owner) and row["lines"]:
            path = Path(*owner.split(".")).with_suffix(".lean")
            start, end = row["lines"]
            lines = (ROOT / path).read_text().splitlines()
            if not 1 <= start <= end <= len(lines):
                raise ValueError(f"Invalid source range for {name}")
            row["code"] = "\n".join(lines[start-1:end])
            row["link"] = f"{path.as_posix()}#L{start}-L{end}"
        result[name] = dict(row, signature=signature, axioms=" ".join(axioms.split()))
    return result


def snapshot():
    revision = run("git", "rev-parse", "HEAD").strip()
    dirty = bool(run("git", "status", "--porcelain"))
    return revision, dirty


def repository():
    remote = subprocess.run(["git", "remote", "get-url", "origin"], cwd=ROOT,
                            capture_output=True, text=True).stdout.strip().removesuffix(".git")
    match = re.fullmatch(r"(?:https://github\.com/|git@github\.com:)([\w.-]+/[\w.-]+)", remote)
    return f"https://github.com/{match[1]}" if match else None


def attached_review(report, revision, dirty, case):
    """Read the existing unsigned record without inferring what its claim covers."""
    prefix = acceptance.HEADER.format(revision=revision) + "\n\n"
    if dirty or not report.startswith(prefix):
        raise ValueError("Expected a certificate for this clean revision")
    summary, _, evidence = report[len(prefix):].partition("\n\n## Passed checks\n\n")
    # Split only on the printer's field labels. Keep multiline prose and limits.
    summary = dedent(summary)
    fields = acceptance.REVIEW_FIELDS
    labels = [f"{key.title():12}" for key in fields]
    parts = re.split("^(" + "|".join(labels) + ")", summary, flags=re.MULTILINE)
    if parts[0] or parts[1::2] != labels:
        raise ValueError("Incomplete or ambiguous certificate review")
    review = {key: value.removesuffix("\n") for key, value in zip(fields, parts[2::2], strict=True)}

    checks = "\n".join(f"- `{shlex.join(command)}`" for command in acceptance.CHECKS)
    audit, _, client = evidence.partition(f"\n\n{acceptance.CLIENT_HEADING}\n\n```lean\n")
    probe, _, output = client.partition("\n```\n\n```text\n")
    result, end, extra = output.partition("\n```\n\n" + acceptance.LIMITS)
    if (not audit.startswith(checks + "\n\n") or not audit[len(checks):].strip()
            or not result.strip() or not end or extra.strip()):
        raise ValueError("Incomplete certificate evidence")
    names = re.findall(r"^assert_no_sorry (\S+)$", probe, re.MULTILINE)
    module = case["module"]
    acceptance.validate(dict(review, revision=revision, module=module, declarations=names))
    if probe != acceptance.public_client(module, names).rstrip():
        raise ValueError("Certificate import or client mismatch")
    linked = sorted(set(names) & {n for step in case["steps"] for n in step["lean"]})
    if not linked:
        raise ValueError("Certificate has no listed client in this comparison")
    return linked, summary


def render(case, graph=None, certificate=None):
    names = validate(case)
    nodes = source_nodes(case, graph)
    rev, dirty = snapshot()
    covered, review = [], None
    if certificate is not None:
        covered, review = attached_review(certificate, rev, dirty, case)
    run("lake", "--no-cache", "build", "--no-build", "--wfail", "+" + case["module"])
    found = inspect(case["module"], names)
    run("lake", "env", "lean", *FLAGS, case["test"])
    if snapshot() != (rev, dirty):
        raise ValueError("Checkout changed while reading")
    data = dict(case=case, nodes=nodes, found=found, revision=rev, dirty=dirty, repo=repository(),
                certificate=certificate, covered=covered, review=review,
                toolchain=(ROOT / "lean-toolchain").read_text().strip())
    # All external strings are data. The reader uses textContent.
    payload = json.dumps(data, ensure_ascii=False).replace("<", r"\u003c")
    return Path(__file__).with_suffix(".html").read_text().replace("{{PAYLOAD}}", payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("note", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--graph", type=Path, help="published proof_depgraph.py --json export")
    parser.add_argument("--certificate", type=Path, help="include an existing unsigned acceptance report")
    args = parser.parse_args()
    try:
        case = json.loads(args.note.read_text())
        if args.output.exists():
            raise ValueError("Choose a new output path")
        html = render(case, args.graph.read_bytes() if args.graph else None,
                      args.certificate.read_text() if args.certificate else None)
        with args.output.open("x", encoding="utf-8") as handle:
            handle.write(html)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
