"""Build the Tosatti checklist and graph using the relocated public declaration audit.

Port of papers/Tosatti-KAWA/scripts/{catalog,explorer}.py at a6d0c393.
Run scripts/check_kawa.py with the same checkout first. The graph describes
lecture prerequisites. The audit identifies providers for the linked names.
"""

import argparse
from collections import Counter
import csv
import graphlib
import io
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DOCS = ROOT / "papers/Tosatti-KAWA/docs"
AUDIT = ROOT / "docs/kawa-audits/axioms.tsv"
STATUS = {
    "Original claim proved": "V",
    "Definition implemented": "D",
    "Counterexample and correction proved": "C",
    "Partial": "P",
    "Incomplete": "N",
}
CLAIMS = {"Lemma", "Proposition", "Theorem", "Corollary"}


def records(path):
    with path.open(encoding="utf8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        fields = reader.fieldnames
        if not fields or len(fields) != len(set(fields)):
            raise ValueError(f"Malformed header in {path}")
        rows = list(reader)
    if any(None in row or None in row.values() for row in rows):
        raise ValueError(f"Malformed row in {path}")
    return rows


def dependencies(row):
    return [d.strip() for d in row["prerequisites"].split(",") if d.strip() not in ("", "—")]


def indexed(rows):
    result = {row["ID"]: row for row in rows}
    if len(result) != len(rows) or "" in result:
        raise ValueError("Missing or repeated source identifier")
    return result


def source_links(row, public, *, refresh=False):
    names, urls = row["declarations"].split(), row["sourceLinks"].split()
    if names == urls == ["—"]:
        return []
    if not names or len(names) != len(urls):
        raise ValueError(f"Missing source location for {row['ID']}")
    links = []
    for name, url in zip(names, urls, strict=True):
        match = re.fullmatch(r"\.\./\.\./\.\./(LeanGeometry(?:/[A-Za-z0-9_]+)+)\.lean#L([1-9]\d*)", url)
        if not match or (match[1].replace("/", "."), name) not in public:
            raise ValueError(f"Missing public provider for {name} at {url}")
        path = ROOT / (match[1] + ".lean")
        source = path.read_text(encoding="utf8").splitlines()
        line = int(match[2])
        last = re.escape(name.split(".")[-1])
        pattern = re.compile(rf"\b(?:def|abbrev|theorem|lemma|structure|inductive|instance|alias)\s+"
                             rf"(?:[\w']+\.)*{last}(?![\w'.])")
        candidates = [i for i, text in enumerate(source) if pattern.search(text)]
        index = ROOT / ".lake/build/lib/lean" / (match[1] + ".ilean")
        # Two namespaces in one file can use the same short name. If built,
        # check the exact selection even when the old line looks plausible.
        if (len(candidates) > 1 and index.is_file()) or (refresh and line - 1 not in candidates):
            data = json.loads(index.read_bytes())
            span = data["decls"].get(name, [])
            if data["module"] != match[1].replace("/", ".") or len(span) != 8 or span[4] not in candidates:
                raise ValueError(f"Check {name} in {path} and rebuild its index.")
            candidates = [span[4]]
            if refresh:
                url = f"{url.split('#')[0]}#L{span[4] + 1}"
                line = span[4] + 1
        if line - 1 not in candidates:
            fix = "Build the module and run python3 scripts/kawa/catalog.py to refresh line numbers."
            raise ValueError(f"Broken declaration link for {name} at {url}. {fix}")
        links.append(dict(decl=name, href=url))
    return links


def render(audit, *, refresh=False):
    table = indexed(records(DOCS / "progress.tsv"))
    order = indexed(records(DOCS / "order.tsv"))
    if {k: dependencies(v) for k, v in order.items()} != {k: dependencies(v) for k, v in table.items()}:
        raise ValueError("Mismatched lecture dependencies")
    public = {(x["module"], x["declaration"]) for x in records(audit) if x["visibility"] == "public"}
    rows = list(table.values())
    numbered = [row for row in rows if row["ID"][0].isdigit()]
    claims = [row for row in numbered if row["kind"] in CLAIMS]
    other = [row for row in rows if not row["ID"][0].isdigit()]
    header = (DOCS / "Checklist.md").read_text(encoding="utf8").split("## Section 1\n", 1)[0].rstrip()
    for label, group in (("Numbered claims", claims), ("All numbered items", numbered),
                         ("Unnumbered items", other), ("All tracked items", rows)):
        count = Counter(row["status"] for row in group)
        if set(count) - STATUS.keys():
            raise ValueError("Unknown proof status")
        totals = [len(group), *(count[s] for s in STATUS)]
        line = "| " + label + " | " + " | ".join(map(str, totals)) + " |"
        header, changed = re.subn(r"^\| " + label + r" .*", line, header, flags=re.M)
        if changed != 1:
            raise ValueError(f"Missing or duplicate count row for {label}")
    lines, section, items = [header], None, {}
    moved = False
    for key, row in table.items():
        chapter = re.search(r"\d", key)[0]
        if section != chapter:
            section = chapter
            lines.extend(("", f"## Section {chapter}", "",
                          "| Source ID | Page | Kind | Mathematical statement | Direct dependencies | Status | Lean declarations and gaps |",
                          "| --- | --- | --- | --- | --- | --- | --- |"))
        links = source_links(row, public, refresh=refresh)
        if refresh and links:
            updated = " ".join(link["href"] for link in links)
            moved |= updated != row["sourceLinks"]
            row["sourceLinks"] = updated
        page = re.search(r"\d+", row["page"])[0]
        label = f"[{row['page']}](https://arxiv.org/pdf/1508.04823v5#page={page})"
        evidence = [f"[{link['decl']}]({link['href']})" for link in links]
        cells = [f"`{key}`", label, row["kind"], row["statement"], row["prerequisites"], row["status"],
                 " ".join([*evidence, row["result"]]).strip() or "—"]
        lines.append("| " + " | ".join(cell.replace("|", r"\|") for cell in cells) + " |")
        item = {k: row[k] for k in ("kind", "page", "statement", "evidence", "status", "result")}
        item.update(dependencies=dependencies(row), code=STATUS[row["status"]], tex=row["texLines"], links=links)
        items[key] = item
    equations = indexed(records(DOCS / "equations.tsv"))
    refs = indexed(records(DOCS / "references.tsv"))
    if items.keys() & (equations.keys() | refs.keys()) or equations.keys() & refs.keys():
        raise ValueError("Repeated identifiers across lecture items, equations or references")
    for key, row in equations.items():
        items[key] = dict(kind="Equation", page=row["page"], label=row["label"], dependencies=dependencies(row))
    for key, row in refs.items():
        items[key] = dict(kind="External", page=row["page"], citation=f"Reference in the notes [{key[1:]}] · {row['bibkey']}",
                          dependencies=[])
    graph = {key: item["dependencies"] for key, item in items.items()}
    known = set(graphlib.TopologicalSorter(graph).static_order())
    if known != items.keys():
        raise ValueError(f"Unknown prerequisites {known - items.keys()}")
    db = json.dumps(dict(items=items, order=list(items)), ensure_ascii=False, separators=(",", ":"))
    template = (HERE / "explorer.html.in").read_text(encoding="utf8")
    if template.count("/*CATALOG*/") != 1:
        raise ValueError("Expected one graph insertion point")
    graph_page = template.replace("/*CATALOG*/", db.replace("<", r"\u003c"))
    print(len(items), "nodes,", sum(map(len, graph.values())), "edges,",
          sum(len(item.get("links", [])) for item in items.values()), "public source links")
    files = {"Checklist.md": "\n".join(lines) + "\n", "Dependencies.html": graph_page}
    if moved:
        text = io.StringIO()
        writer = csv.DictWriter(text, rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
        files["progress.tsv"] = text.getvalue()
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, default=AUDIT, help="axioms.tsv from scripts/check_kawa.py")
    parser.add_argument("--check", action="store_true", help="reject stale files without rewriting them")
    args = parser.parse_args()
    try:
        for file, text in render(args.audit, refresh=not args.check).items():
            path = DOCS / file
            if args.check:
                if path.read_bytes() != text.encode("utf8"):
                    raise ValueError(f"Regenerate {path}")
            else:
                path.write_text(text, encoding="utf8")
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Cannot verify the lecture catalog. {error}\n")


if __name__ == "__main__":
    main()
