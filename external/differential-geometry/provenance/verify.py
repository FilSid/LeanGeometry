"""Read pinned Git objects for the Kurosh and Grushko provenance supplement."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EXTERNAL = "DifferentialGeometry/External/"
QIN = "260d78bde1734eea2c25ed8b015c254d680f481f"
GRAPH = "c918a72c5170503c98fd66a0f3116b7bfcd1250c"
WRAPPER = "ef1f70db49792bb9bdb0c40eeec48168fca53393"
HALL = "449124d5b5659f0c34b5fbb46ffb671eeac4e08e"
REPOS = {
    QIN: "qinz1yang/differential-geometry",
    GRAPH: "Arthur742Ramos/GraphCoveringTheory",
    WRAPPER: "Arthur742Ramos/GrushkoNeumannTheorem",
    HALL: "Arthur742Ramos/MarshallHallTheorem",
}
AUTHORS = ["Arthur Freitas Ramos", "David Barros Hulak", "Ruy J. G. B. de Queiroz"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(ok, context):
    if not ok:
        raise ValueError(context)


def names(blob):
    # A lexical cross-check only. The recorded hashes cover the entire files.
    return re.findall(
        r"^(?:@\[[^\]]+\]\s*)?(?:(?:private|noncomputable|protected|unsafe)\s+)*"
        r"(?:theorem|def|instance|lemma|abbrev|structure|inductive|class)\s+([\w.']+)",
        blob.decode(), re.MULTILINE)


def compare(objects, diffs):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", objects, *args],
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})

    def blob(commit, path):
        return git("cat-file", "blob", commit + ":" + path)

    def paths(commit):
        records = git("ls-tree", "-rz", "--name-only", commit)
        check(records.endswith(b"\0"), "Incomplete tree at " + commit)
        return records[:-1].decode().split("\0")

    def diff(old, new, before, after, tag):
        if diffs:
            name = tag + "-" + Path(before).name + ".diff"
            with (diffs / name).open("x", encoding="utf-8") as out:
                out.writelines(difflib.unified_diff(
                    old.decode().splitlines(True), new.decode().splitlines(True),
                    fromfile=before, tofile=after))

    license_text = blob(QIN, "LICENSE")
    projects = {}
    for commit, repo in REPOS.items():
        info = {"commit": commit}
        projects[repo] = info
        if commit == QIN:
            continue
        check(blob(commit, "LICENSE") == license_text, repo + " license changed")
        check(not any(Path(p).name.upper().split(".")[0] == "NOTICE" for p in paths(commit)),
              repo + " contains a notice requiring review")
        metadata = blob(commit, "formalization.yaml")
        authors = metadata.decode().split("  authors:\n", 1)[1].split("  license:", 1)[0]
        check(re.findall(r'^    - "(.+)"$', authors, re.M) == AUTHORS, repo + " authors")
        check(b'  license: "Apache-2.0"' in metadata, repo + " declared license")
        info.update(authors=AUTHORS, formalization_sha256=sha(metadata))
    attribution = blob(WRAPPER, "PROVENANCE.md")
    check(HALL.encode() in attribution, "Wrapper provenance")
    check((HERE / "GrushkoNeumannTheorem-PROVENANCE.md").read_bytes() == attribution,
          "Wrapper provenance copy")
    for file in ["LICENSE-GraphCoveringTheory", "GrushkoNeumannTheorem/LICENSE"]:
        check((HERE.parent / EXTERNAL / file).read_bytes() == license_text, file)

    rows = []
    qin_paths = paths(QIN)
    for source, expected in [(GRAPH, 19), (WRAPPER, 14)]:
        group = REPOS[source].split("/")[1]
        root = EXTERNAL + group + "/"
        files = [p for p in qin_paths if p.startswith(root) and p.endswith(".lean")]
        check(len(files) == expected, group + " file count")
        for path in files:
            origin = path.removeprefix(EXTERNAL if source == GRAPH else root)
            port, original = blob(QIN, path), blob(source, origin)
            check(names(original) == names(port), "Declaration sequence differs in " + path)
            explicit = source.encode() in port.split(b"\nmodule\n")[0]
            check(explicit == (origin not in {"MarshallHall/Grushko.lean",
                                               "MarshallHall/GrushkoGeneral.lean"}), path)
            row = dict(qin=path, qin_sha256=sha(port), repository=REPOS[source],
                       source=origin, source_sha256=sha(original), header_pin=explicit,
                       lexical_names=len(names(original)))
            diff(original, port, origin, path, "qin")
            if source == WRAPPER:
                hall = blob(HALL, origin)
                row["marshall_hall_sha256"] = sha(hall)
                if not explicit:
                    check(hall == original, "Ambiguous source for " + path)
                diff(hall, original, "MarshallHallTheorem/" + origin,
                     "GrushkoNeumannTheorem/" + origin, "wrapper")
            rows.append(row)
    return dict(projects=projects, apache_2_0_sha256=sha(license_text),
                wrapper_provenance_sha256=sha(attribution), files=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objects", type=Path, help="Git repository containing the four commits")
    parser.add_argument("--diffs", type=Path, help="Write review diffs to a new directory")
    parser.add_argument("--print", dest="emit", action="store_true", help="Print the current inventory")
    args = parser.parse_args()
    if args.diffs:
        args.diffs.mkdir()
    result = compare(args.objects, args.diffs)
    if args.emit:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        check(result == json.loads((HERE / "SOURCES.json").read_bytes()),
              "Public sources differ from the recorded inventory")
        print("Verified 33 Qin files and 14 Marshall Hall comparisons at the pinned commits.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as e:
        sys.exit(str(e))
