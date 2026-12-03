"""Produce two module-mode Lean sources from Qin's pinned Git objects."""

from pathlib import Path
import subprocess
import sys
import tempfile


LEAVES = (Path("Geometry/Metric/Basic.lean"), Path("Geometry/Connection/Trivial.lean"))


def prepare(upstream: Path, revision: str, patch: Path, output: Path) -> None:
    git = ["git", "-C", str(upstream)]
    actual = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise ValueError(f"QinCompat requires {revision}, but Lake resolved {actual}")

    output.mkdir(parents=True, exist_ok=True)
    # Keep temporary files on the output filesystem so replacement is atomic.
    with tempfile.TemporaryDirectory(dir=output) as directory:
        stage = Path(directory)
        # A nested temporary repository makes patch paths relative to this tree
        # even when this package itself lives inside someone else's Git checkout.
        subprocess.run(["git", "init", "--quiet", str(stage)], check=True)
        for leaf in LEAVES:
            path = Path("DifferentialGeometry") / leaf
            source = stage / path
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(subprocess.check_output(
                [*git, "cat-file", "blob", f"{revision}:{path.as_posix()}"]
            ))

        subprocess.run(["git", "apply", "--no-index", str(patch.resolve())], cwd=stage, check=True)
        for leaf in LEAVES:
            path = Path("DifferentialGeometry") / leaf
            source = stage / path
            notice = (
                "/- Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.\n"
                f"From qinz1yang/differential-geometry at {revision}, {path.as_posix()}.\n"
                "Modified by LeanGeometry for Lean module and export visibility. -/\n"
            )
            content = notice.encode() + source.read_bytes()
            dest = output / "QinCompat" / leaf
            if not dest.exists() or dest.read_bytes() != content:
                dest.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(content)
                source.replace(dest)


if __name__ == "__main__":
    upstream, revision, patch, output = sys.argv[1:]
    prepare(Path(upstream), revision, Path(patch), Path(output))
