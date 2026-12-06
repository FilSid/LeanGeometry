#!/usr/bin/env python3
"""Check that the Lake manifest agrees with the repository's dependency pins."""
from pathlib import Path
import json
import re
import tomllib

root = Path(__file__).resolve().parents[1]
def read(name: str) -> str:
    return (root / name).read_text(encoding="utf-8")

toolchain = read("lean-toolchain").strip()
if not re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?", toolchain):
    raise SystemExit(f"Expected a pinned leanprover/lean4 toolchain, got {toolchain}")

lock = json.loads(read("lake-manifest.json"))["packages"]
packages = {item["name"]: item for item in lock}
if len(packages) != len(lock):
    raise SystemExit("Duplicate package name in lake-manifest.json")
for name, item in packages.items():
    if item["type"] == "git" and not re.fullmatch(r"[0-9a-f]{40}", item["rev"]):
        raise SystemExit(f"{name}: missing immutable Git revision")
for req in tomllib.loads(read("lakefile.toml")).get("require", []):
    name = req["name"]
    actual = packages.get(name)
    if actual is None:
        raise SystemExit(f"{name}: missing from manifest")
    if "git" in req:
        if (actual["type"] != "git" or actual["rev"] != req.get("rev")
            or actual["url"].removesuffix(".git") != req["git"].removesuffix(".git")):
            raise SystemExit(f"{name}: Git URL or revision differs from lakefile.toml")
    if "path" in req and (actual["type"] != "path" or actual["dir"] != req["path"]):
        raise SystemExit(f"{name}: path differs from lakefile.toml")
print(f"{toolchain} with {len(packages)} locked Lake packages")
