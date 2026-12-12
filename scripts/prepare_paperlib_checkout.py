#!/usr/bin/env python3
"""Optional small native Git checkout of the PaperLib modules used by CI."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(PaperLib(?:\.[\w]+)+)", re.M)


def git(repo: Path, *args: str, stdin: str | None = None) -> str:
    return subprocess.run(
        ["git", "-C", str(repo), *args], input=stdin, stdout=subprocess.PIPE,
        text=True, encoding="utf-8", check=True,
    ).stdout.strip()


def closure(repo: Path, rev: str, smoke: Path) -> list[str]:
    todo = IMPORT.findall(smoke.read_text(encoding="utf-8"))
    if not todo:
        raise SystemExit("No PaperLib imports found in downstream smoke test")
    seen: set[str] = set()
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        source = git(repo, "show", f"{rev}:{module.replace('.', '/')}.lean")
        todo.extend(IMPORT.findall(source))
    return sorted("/" + name.replace(".", "/") + ".lean" for name in seen)


def main() -> None:
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    spec = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    req = next(entry for entry in spec["require"] if entry["name"] == "FormalPapers")
    pinned = next(entry for entry in lock["packages"] if entry["name"] == "FormalPapers")
    rev = pinned["rev"]
    if not re.fullmatch(r"[0-9a-f]{40}", rev) or rev != req["rev"] or pinned["url"] != req["git"]:
        raise SystemExit("FormalPapers configuration and lock disagree")
    package = ROOT / lock["packagesDir"] / pinned["name"]
    smoke = ROOT / "test/LeanGeometryTests/PaperLibSmoke.lean"
    if package.exists():
        if git(package, "rev-parse", "HEAD") != rev:
            raise SystemExit("Existing FormalPapers checkout is at a different revision; leaving it untouched")
        if git(package, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit("Existing FormalPapers tracked files are modified; leaving them untouched")
        for file in (pinned["configFile"], pinned["manifestFile"], "lean-toolchain"):
            if not (package / file).is_file():
                raise SystemExit(f"Existing FormalPapers checkout misses {file}; widen it before building")
        paths = closure(package, rev, smoke)
        if any(not (package / path.lstrip("/")).is_file() for path in paths):
            raise SystemExit("Existing FormalPapers sparse checkout misses modules; widen it before building")
        print(f"Existing FormalPapers checkout covers {len(paths)} modules at {rev}")
        return

    package.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".paperlib-checkout-", dir=package.parent) as tmp:
        repo = Path(tmp) / "repo"
        repo.mkdir()
        git(repo, "init", "-q")
        git(repo, "remote", "add", "origin", req["git"])
        git(repo, "fetch", "--depth=1", "origin", rev)
        paths = closure(repo, rev, smoke)
        git(repo, "sparse-checkout", "set", "--no-cone", "--stdin",
            stdin="\n".join(["/*", "!/*/", *paths]) + "\n")
        git(repo, "checkout", "--quiet", "--detach", rev)
        if git(repo, "rev-parse", "HEAD") != rev or git(repo, "status", "--porcelain"):
            raise SystemExit("Cannot verify sparse checkout at the locked FormalPapers revision")
        repo.rename(package)
    print(f"Prepared {len(paths)} FormalPapers modules at {rev}, without changing any source")


if __name__ == "__main__":
    main()
