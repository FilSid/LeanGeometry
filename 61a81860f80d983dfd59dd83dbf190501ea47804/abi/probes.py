"""Run with lake env python3 .../probes.py in the updated source checkout."""
import csv
from pathlib import Path
import re
import subprocess

with Path(__file__).with_name("validated.tsv").open() as stream:
    moved = [row for row in csv.DictReader(stream, delimiter="\t") if row["scope"] == "moved public"]
assert len({row["name"] for row in moved}) == len(moved) == 42
for column, count in [("from", 11), ("to", 10)]:
    groups = {}
    for row in moved:
        groups.setdefault(row[column], []).append(row["name"])
    assert len(groups) == count
    for module, names in sorted(groups.items()):
        source = f"module\nimport {module}\nimport Mathlib.Util.AssertNoSorry\n"
        for name in names:
            source += f"#print sig {name}\nassert_no_sorry {name}\n#print axioms {name}\n"
        proc = subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
                              input=source, text=True, capture_output=True)
        if proc.returncode:
            print(proc.stdout, proc.stderr)
            proc.check_returncode()
        for axioms in re.findall(r"depends on axioms: \[([^]]*)\]", proc.stdout):
            assert set(a.strip() for a in axioms.split(",")) <= {"propext", "Quot.sound", "Classical.choice"}
        print(f"PASS {module} ({len(names)})", flush=True)
