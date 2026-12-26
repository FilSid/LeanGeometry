#!/usr/bin/env python3
"""Check that the Lake manifest agrees with the repository's dependency pins."""
from pathlib import Path
import json
import re
import tomllib

if __package__:
    from .prepare_paperlib_checkout import paperlib_pin
else:
    from prepare_paperlib_checkout import paperlib_pin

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


def check_git(name: str, url: str, rev: str, source: str) -> None:
    actual = packages.get(name, {})
    if (
        actual.get("type") != "git"
        or actual.get("rev") != rev
        or actual.get("inputRev") != rev
        or actual.get("url", "").removesuffix(".git") != url.removesuffix(".git")
    ):
        raise SystemExit(f"{name}: missing or inconsistent Git pin relative to {source}")


requirements = tomllib.loads(read("lakefile.toml"))["require"]
for req in requirements:
    name = req["name"]
    actual = packages.get(name)
    if actual is None:
        raise SystemExit(f"{name}: missing from manifest")
    if "git" in req:
        check_git(name, req["git"], req.get("rev", ""), "lakefile.toml")
    if "path" in req and (actual["type"] != "path" or actual["dir"] != req["path"]):
        raise SystemExit(f"{name}: path differs from lakefile.toml")

# Also cover the adopted providers reached through local compatibility packages.
upstreams = json.loads(read("docs/upstreams.json"))
if upstreams["project"]["lean_toolchain"] != toolchain:
    raise SystemExit("lean-toolchain differs from docs/upstreams.json")
if upstreams["project"]["direct_dependencies"] != [req["name"] for req in requirements]:
    raise SystemExit("Direct dependencies differ from docs/upstreams.json")
local = {rec["package"]: (slug, rec) for slug, rec in upstreams["vendored"].items()
         if rec["status"] == "adopted"}
for provider in upstreams["adopted"]:
    name = provider["package"]
    if name in local:
        slug, rec = local.pop(name)
        actual = packages.get(name, {})
        if (actual.get("type") != "path" or actual.get("dir") != f"external/{slug}"
                or actual.get("configFile") != "lakefile.toml" or actual.get("inherited") is not False
                or actual.get("manifestFile") != "lake-manifest.json" or actual.get("copy") is not False
                or any(provider[k] != rec[k] for k in ("repo", "revision"))):
            raise SystemExit(f"{name}: inconsistent vendored source or Lake path")
    else:
        check_git(name, provider["repo"], provider["revision"], "docs/upstreams.json")
    if (
        provider["lean_toolchain"] != toolchain
        or provider["mathlib_revision"] != packages["mathlib"]["rev"]
    ):
        raise SystemExit(f"{name}: inconsistent Lean or Mathlib version in docs/upstreams.json")

if local:
    raise SystemExit(f"Missing provider metadata for {sorted(local)}")

# PaperLib pins the cslib packages by release tag. Compare their resolved
# commits without requiring those inherited inputRev values to be commit IDs.
paperlib = upstreams["project"]["paperlib_integration"]
pins = paperlib["locked_upstreams"]
paperlib_pin(requirements, lock, paperlib)
for name, revision in pins.items():
    actual = packages.get(name, {})
    if actual.get("type") != "git" or actual.get("rev") != revision:
        raise SystemExit(f"{name}: PaperLib dependency differs from docs/upstreams.json")

print(f"{toolchain} with {len(packages)} locked Lake packages")
