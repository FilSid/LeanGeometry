import csv, json, os, sys
from pathlib import Path
d = Path(__file__).resolve().parent
root = Path(os.environ.get("LG_REPO", "/workspace/LeanGeometry"))
sys.path.insert(0, str(root / "scripts"))
from acceptance import validate
with (d.parent / "scope.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
for name in ["Integral", "Plane"]:
    record = json.loads((d / "final" / (name + ".json")).read_text())
    validate(record)
    assert record["revision"] == "f919e7f61f1fae4f7d07147ffc618a57dd9202ae"
    assert record["author"] == "Hong-Rui" and record["reviewer"] == "Codex /root/de_integral"
    names = [r["declaration"] for r in rows if r["group"] == "D" and r["module"] == record["module"]]
    assert len(names) == 6 and sorted(record["declarations"]) == sorted(names)
    print(record["revision"], record["module"], "acceptance.validate passed, six D names verified")
