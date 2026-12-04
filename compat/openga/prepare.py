"""Port the OpenGA imports of Varifold.Parametrization from their locked Git blobs."""

from pathlib import Path
import subprocess
import sys
import tempfile


def prepare(upstream: Path, revision: str, patch: Path, output: Path) -> None:
    git = ["git", "-C", str(upstream)]
    actual = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise ValueError(f"OpenGACompat requires {revision}, but Lake resolved {actual}")

    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as directory:
        stage = Path(directory)
        subprocess.run(["git", "init", "--quiet", str(stage)], check=True)
        patch_path = str(patch.resolve())
        # Each file in this patch is one member of the audited import closure.
        changes = subprocess.check_output(
            ["git", "apply", "--numstat", "-z", patch_path], cwd=stage
        )
        paths = [Path(line.split(b"\t", 2)[2].decode()) for line in changes.split(b"\0") if line]
        for path in paths:
            source = stage / path
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(subprocess.check_output(
                [*git, "cat-file", "blob", f"{revision}:{path.as_posix()}"]
            ))

        subprocess.run(["git", "apply", "--no-index", patch_path], cwd=stage, check=True)
        for path in paths:
            source = stage / path
            dest = output / "OpenGACompat" / path.relative_to("OpenGALib")
            notice = (
                "/- Copyright 2026 OpenGA contributors. Apache-2.0.\n"
                f"From CloK-Lab/OpenGA at {revision}, {path.as_posix()}.\n"
                "Modified by LeanGeometry for Lean module names and visibility. -/\n"
            )
            content = notice.encode() + source.read_bytes()
            if not dest.exists() or dest.read_bytes() != content:
                dest.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(content)
                source.replace(dest)


if __name__ == "__main__":
    upstream, revision, patch, output = sys.argv[1:]
    prepare(Path(upstream), revision, Path(patch), Path(output))
