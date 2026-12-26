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

# Source provenance and the active Lake graph have different roles.
upstreams = json.loads(read("docs/upstreams.json"))
if upstreams["project"]["lean_toolchain"] != toolchain:
    raise SystemExit("lean-toolchain differs from docs/upstreams.json")
if upstreams["project"]["direct_dependencies"] != [req["name"] for req in requirements]:
    raise SystemExit("Direct dependencies differ from docs/upstreams.json")
local = {rec["package"]: (slug, rec) for slug, rec in upstreams["vendored"].items()
         if rec["status"] == "adopted"}
retired = {rec["repo"].removesuffix(".git").lower() for _, rec in local.values()}
retired.add("https://github.com/scottnarmstrong/ellipticregularitylean")
for name, item in packages.items():
    if item["type"] == "git" and item["url"].rstrip("/").removesuffix(".git").lower() in retired:
        raise SystemExit(f"{name}: retired Git source returned to the root lock")

for provider in upstreams["adopted"]:
    name = provider["package"]
    if name == "elliptic_regularity":
        expected = {
            "PDE.brunn_minkowski": "LeanGeometry.Analysis.PDE.BrunnMinkowski",
            "PDE.GaussianPoincare.gaussian_poincare_full": "LeanGeometry.Analysis.PDE.GaussianPoincare",
        }
        integration = provider["integration"]
        # These subjects can also contain unrelated mathematics. Pin the
        # proof modules here and check their import closure in check_imports.
        providers = [
            "LeanGeometry.Analysis.PDE.BrunnMinkowski",
            "LeanGeometry.Analysis.PDE.Coordinates",
            "LeanGeometry.Analysis.PDE.Euclidean",
            "LeanGeometry.Analysis.PDE.GaussianPoincare",
            "LeanGeometry.Analysis.PDE.Gradient",
            "LeanGeometry.Analysis.PDE.PrekopaLeindler",
            "LeanGeometry.Bridges.PDE.Euclidean",
            "LeanGeometry.Bridges.PDE.Gradient",
        ]
        clients = [f"test/LeanGeometryTests/{topic}Interface.lean"
                   for topic in ("BrunnMinkowski", "GaussianPoincare")]
        if (name in packages or name in local or integration["residual_modules"]
                or integration["tests"] != clients or integration["package"] is not None
                or provider["repo"] != "https://github.com/scottnarmstrong/EllipticRegularityLean"
                or provider["kind"] != "Proved replacement"
                or provider["revision"] != "1e29da02bcc6e3c2359a5b8e0559e76d02ec4002"
                or len(provider["endpoints"]) != len(expected)
                or {e["declaration"]: e["module"] for e in provider["endpoints"]} != expected
                or not all((root / f).is_file() for f in [integration["source"], *integration["tests"]])
                or not set(expected.values()) <= set(integration["providers"])
                or sorted(integration["providers"]) != providers
                or not all((root / p.replace(".", "/")).with_suffix(".lean").is_file() for p in providers)
                or any(e["replacement"] != e["module"].replace(".", "/") + ".lean"
                       for e in provider["endpoints"])):
            raise SystemExit("Stale Elliptic replacement or residual dependency")
    elif name in local:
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

if not any(item["package"] == "elliptic_regularity" for item in upstreams["adopted"]):
    raise SystemExit("Missing Elliptic source comparison")
if local:
    raise SystemExit(f"Missing provider metadata for {sorted(local)}")

# The retained PaperLib graph uses only the shared foundations.
if {"QinCompat", "OpenGACompat", "cslib", "«cslib-frontier»", "cslib-frontier"} & packages.keys():
    raise SystemExit("Obsolete dependency in root Lake graph")
paperlib = upstreams["project"]["paperlib_integration"]
origin = upstreams["vendored"]["paperlib"]
if (paperlib["repo"] != origin["repo"] or
        paperlib["source"] != f"{origin['repo']}/tree/{origin['revision']}/PaperLib" or
        paperlib["manifest"] != f"{origin['repo']}/blob/{origin['revision']}/lake-manifest.json"):
    raise SystemExit("Inconsistent PaperLib source references")

print(f"{toolchain} with {len(packages)} locked Lake packages")
