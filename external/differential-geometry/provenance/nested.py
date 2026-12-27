"""Independent inspection of the archive hashes carried by Qin v1.0.0."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

QIN = "260d78bde1734eea2c25ed8b015c254d680f481f"
EXT = "DifferentialGeometry/External/"


def git(*args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", sys.argv[1], *args],
        env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})


def read(path):
    return git("cat-file", "blob", QIN + ":" + path)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(ok, text):
    if not ok:
        raise ValueError(text)


def inspect_archive(data):
    hashes = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        for item in archive:
            check(item.isfile() or item.isdir(), item.name)
            if item.isfile():
                check(item.name not in hashes, item.name)
                hashes[item.name] = sha(archive.extractfile(item).read())
    return hashes


def main():
    names = git("ls-tree", "-rz", "--name-only", QIN).decode().split("\0")
    licenses = [n for n in names if Path(n).name in {"LICENSE", "APACHE-2.0.txt", "NOTICE"}]
    for name in licenses:
        data = read(name)
        if name != "NOTICE":
            check(b"Apache License" in data and b"Version 2.0" in data, name)
        print(name, sha(data))
    archive_paths = set()
    for group, suffix in [("CanonicalTopology", ""), ("ClassificationOfSurfaces", "_topology_e3c7230"),
                          ("Schoenflies", "_arc_05a43d2"), ("TauCeti", "")]:
        base = EXT + group + "/"
        info = json.loads(read(base + "SOURCE_MAP" + suffix + ".json"))
        archives = {info["archive"]: info["archive_sha256"], **info.get("additional_archives", {})}
        original = {}
        for path, digest in archives.items():
            archive_paths.add(base + path)
            data = read(base + path)
            check(sha(data) == digest, path)
            source = inspect_archive(data)
            original[path] = source
            if "LICENSE" in source:
                check(source["LICENSE"] == sha(read(base + "LICENSE")), "Archive license " + path)
            check(not any(Path(p).name.upper().startswith("NOTICE") for p in source), path)
            print(path, len(source), "regular files,", sum(n.endswith(".lean") for n in source), "Lean")
        if group == "CanonicalTopology":
            late = info["postpin_declaration_map"]
            second, = info["additional_archives"]
            for row in late:
                check(original[second].get(row["source"]) == row["source_sha256"], row["source"])
            previous = json.loads(read(EXT + "CanonicalTopologyProvenance/Ayush4ca15d0de/SOURCE_MAP.json"))
            for row in previous["modules"]:
                check(original[info["archive"]].get(row["source"]) == row["source_sha256"], row["source"])
            print(len(late), "later declaration records and", len(previous["modules"]),
                  "earlier source records match")
        old = []
        for row in info["modules"]:
            path = row.get("archive", info["archive"])
            check(original[path].get(row["source"]) == row["source_sha256"], str(row["source"]))
            old.append((row["external"], row["external_sha256"]))
        for row in info.get("selected_sources", []):
            check(original[info["archive"]].get(row["source"]) == row["sha256"], row["source"])
        for row in info.get("integral_curve_port", {}).get("files", []):
            old.append((row["local"], row["local_sha256"]))
        changed = sum(sha(read(p)) != digest for p, digest in old)
        print(group, len(info["modules"]), "mapped source hashes and",
              len(info.get("selected_sources", [])), "selected source hashes match.",
              changed, "of", len(old), "historical output hashes differ from Qin v1.0.0")
    check(archive_paths == {n for n in names if n.endswith(".tar.gz")}, "Missing archive")
    base = EXT + "RiemannMapping/"
    for row in json.loads(read(base + "SNAPSHOTS.json")):
        check(sha(read(base + row["snapshot"])) == row["sha256"], row["snapshot"])
    print("RiemannMapping snapshots match")
    for group in sorted({p.split("/")[2] for p in names if p.startswith(EXT) and p.endswith(".lean")}):
        files = [p for p in names if p.startswith(EXT + group + "/") and p.endswith(".lean")]
        print(group, len(files), "Lean files")


if __name__ == "__main__":
    main()
