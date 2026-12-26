"""Check the compiler and run independent clients in one project Lake environment."""

import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys

if __package__:
    from .acceptance import AXIOM_RECORD, ROOT, STANDARD_AXIOMS
else:
    from acceptance import AXIOM_RECORD, ROOT, STANDARD_AXIOMS


# LibraryAxioms.lean has a separate --run invocation. Its output goes in each certificate.
CLIENTS = (
    "PaperLibImports.lean",
    "DLSMain.lean",
    "IlmanenFlowAxioms.lean",
    "QValuedAxioms.lean",
    "DLSIntrinsic.lean",
    "GaussianDensityPublic.lean",
    "InitialGaussianPublic.lean",
    "GaussianAxioms.lean",
    "InitialGaussianAxioms.lean",
)
PROJECTION = "LeanGeometry.GMT.MeanCurvatureFlow.continuousAt_chart_normalProjection"


def check_compiler():
    expected = json.loads((ROOT / "docs/upstreams.json").read_text())["project"]["lean_revision"]
    actual = subprocess.check_output(["lean", "--githash"], cwd=ROOT, text=True).strip()
    if not re.fullmatch("[a-f0-9]{40}", actual) or actual != expected:
        raise ValueError(f"Lean revision {actual} differs from docs/upstreams.json ({expected})")
    print("Lean revision", actual, flush=True)


def check_gaussian(path, output):
    names = re.findall(r"^#print axioms (\S+)$", path.read_text(), re.MULTILINE)
    if path.name == "GaussianAxioms.lean" and PROJECTION not in names:
        raise ValueError(f"Missing named audit of {PROJECTION}")
    records = list(AXIOM_RECORD.finditer(output))
    if not names or [record[1] for record in records] != names:
        raise ValueError(f"Missing or mismatched axiom evidence in {path.name}")
    for record in records:
        if record[2] and set(re.split(r",\s+", record[2])) - STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axiom for {record[1]}")


def run_clients():
    directory = ROOT / "test/independent"
    sources = {str(path.relative_to(directory)) for path in directory.rglob("*.lean")}
    expected = {*CLIENTS, "LibraryAxioms.lean"}
    if sources != expected:
        raise ValueError(f"Independent client inventory mismatch: {sorted(sources ^ expected)}")
    for name in CLIENTS:
        path = directory / name
        command = ["lean", "-DwarningAsError=true", str(path.relative_to(ROOT))]
        print("Checking", shlex.join(command), flush=True)
        result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if name in ("GaussianAxioms.lean", "InitialGaussianAxioms.lean"):
            check_gaussian(path, result.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler-only", action="store_true", help="verify the compiler before building")
    options = parser.parse_args()
    try:
        check_compiler()
        if not options.compiler_only:
            run_clients()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
