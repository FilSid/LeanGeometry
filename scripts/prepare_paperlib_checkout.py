#!/usr/bin/env python3
"""Optional small native Git checkout of the PaperLib modules used by CI."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
if __package__:
    from .check_imports import imports
else:
    # The environment bootstrap also loads this file via runpy from outside scripts/.
    sys.path.insert(0, str(ROOT / "scripts"))
    from check_imports import imports


def git(repo: Path, *args: str, stdin: str | None = None) -> str:
    return subprocess.run(
        ["git", "-C", str(repo), *args], input=stdin, stdout=subprocess.PIPE,
        text=True, encoding="utf-8", check=True,
    ).stdout.strip()


def closure(repo: Path, rev: str, smoke: Path) -> list[str]:
    def paper_modules(names):
        return {m for m in names if m == "PaperLib" or m.startswith("PaperLib.")}

    patterns = ("LeanGeometry.lean", "LeanGeometry/**/*.lean", "test/**/*.lean", "examples/starter/*.lean")
    paths = {str(p): p for pattern in patterns for p in ROOT.glob(pattern)}
    key = str(smoke.resolve())
    paths[key] = smoke
    clients = imports(paths)
    if not paper_modules(clients[key]):
        raise SystemExit("No PaperLib imports found in downstream smoke test")

    # Parse one dependency layer per Lean call without checking out the entire upstream.
    pending = paper_modules(set().union(*clients.values()))
    seen = set()
    with tempfile.TemporaryDirectory() as tmp:
        while pending:
            files = {}
            for module in sorted(pending):
                if not re.fullmatch(r"PaperLib(?:\.\w+)*", module):
                    raise SystemExit(f"Unsupported sparse module {module!r}. Use a full checkout.")
                path = Path(tmp) / (module + ".lean")
                path.write_text(git(repo, "show", f"{rev}:{module.replace('.', '/')}.lean"), encoding="utf-8")
                files[module] = path
            seen.update(pending)
            pending = paper_modules(set().union(*imports(files).values())) - seen
    return sorted("/" + name.replace(".", "/") + ".lean" for name in seen)


def paperlib_pin(requirements: list[dict], packages: list[dict], source: dict) -> dict:
    """Locate the direct PaperLib package by repository, preserving its exact pin."""
    repo = source["repo"].removesuffix(".git")
    matches = [r for r in requirements if r.get("git", "").removesuffix(".git") == repo]
    if len(matches) != 1 or not re.fullmatch(r"[\w-]+", matches[0]["name"]):
        raise SystemExit(f"Expected one PaperLib package for {repo}")
    req = matches[0]
    entries = [p for p in packages if p["name"] == req["name"]]
    if len(entries) != 1:
        raise SystemExit(f"Expected one manifest entry for {req['name']}")
    pin = entries[0]
    rev = source["locked_upstreams"].get(req["name"], "")
    if (not re.fullmatch(r"[0-9a-f]{40}", rev) or pin["type"] != "git"
            or pin["url"] != req["git"] or pin["rev"] != rev
            or pin["inputRev"] != rev or req["rev"] != rev):
        raise SystemExit("PaperLib configuration, upstream record and lock disagree")
    return pin


def main() -> None:
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    spec = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    upstreams = json.loads((ROOT / "docs/upstreams.json").read_text(encoding="utf-8"))
    pinned = paperlib_pin(spec["require"], lock["packages"], upstreams["project"]["paperlib_integration"])
    rev = pinned["rev"]
    package = ROOT / lock["packagesDir"] / pinned["name"]
    smoke = ROOT / "test/LeanGeometryTests/PaperLibSmoke.lean"
    if package.exists():
        if git(package, "rev-parse", "HEAD") != rev:
            raise SystemExit("Existing PaperLib checkout is at a different revision; leaving it untouched")
        if git(package, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit("Existing PaperLib tracked files are modified; leaving them untouched")
        for file in (pinned["configFile"], pinned["manifestFile"], "lean-toolchain"):
            if not (package / file).is_file():
                raise SystemExit(f"Existing PaperLib checkout misses {file}; widen it before building")
        paths = closure(package, rev, smoke)
        if any(not (package / path.lstrip("/")).is_file() for path in paths):
            raise SystemExit("Existing PaperLib sparse checkout misses modules; widen it before building")
        print(f"Existing PaperLib checkout covers {len(paths)} modules at {rev}")
        return

    package.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".paperlib-checkout-", dir=package.parent) as tmp:
        repo = Path(tmp) / "repo"
        repo.mkdir()
        git(repo, "init", "-q")
        git(repo, "remote", "add", "origin", pinned["url"])
        git(repo, "fetch", "--depth=1", "origin", rev)
        paths = closure(repo, rev, smoke)
        git(repo, "sparse-checkout", "set", "--no-cone", "--stdin",
            stdin="\n".join(["/*", "!/*/", *paths]) + "\n")
        git(repo, "checkout", "--quiet", "--detach", rev)
        if git(repo, "rev-parse", "HEAD") != rev or git(repo, "status", "--porcelain"):
            raise SystemExit("Cannot verify sparse checkout at the locked PaperLib revision")
        repo.rename(package)
    print(f"Prepared {len(paths)} PaperLib modules at {rev}, without changing any source")


if __name__ == "__main__":
    main()
