"""Generate module-mode Lean sources from Qin's pinned Git objects."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile


UPSTREAM_NAMESPACE = "DifferentialGeometry"
COMPAT_NAMESPACE = "QinCompat"
GEOMETRY_LEAVES = (
    Path("Geometry/Metric/Basic.lean"),
)
EULER_ROOT = "DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic"
POLYGON_ROOT = "DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation"
IMPORT = re.compile(r"^import +([\w.]+)(.*)$", re.MULTILINE)


def module_path(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def read_pinned(git: list[str], revision: str, path: Path, stage: Path) -> Path:
    source = stage / path
    if not source.is_file():
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(
            subprocess.check_output([*git, "cat-file", "blob", f"{revision}:{path.as_posix()}"])
        )
    return source


def module_closure(git: list[str], revision: str, stage: Path) -> set[Path]:
    pending = [EULER_ROOT, POLYGON_ROOT]
    paths: set[Path] = set()
    while pending:
        path = module_path(pending.pop())
        if path in paths:
            continue
        paths.add(path)
        source = read_pinned(git, revision, path, stage)
        pending.extend(
            match[1]
            for match in IMPORT.finditer(source.read_text())
            if match[1].startswith(f"{UPSTREAM_NAMESPACE}.")
        )
    return paths


def module_mode(source: str) -> str:
    imports = list(IMPORT.finditer(source))
    start, end = imports[0].start(), imports[-1].end()
    if source[start:end].count("\n") != len(imports) - 1:
        raise ValueError("Expected a contiguous import header in the pinned topology sources")
    header = []
    for match in imports:
        name = match[1]
        if name.startswith(f"{UPSTREAM_NAMESPACE}."):
            name = COMPAT_NAMESPACE + name[len(UPSTREAM_NAMESPACE):]
        header.append(f"public import {name}{match[2]}\n")
    return "module\n\n" + source[:start] + "".join(header) + (
        "\n@[expose] public section\n" + source[end:] + "\nend\n"
    )


def prepare(
    upstream: Path, revision: str, patch: Path, euler_patch: Path, polygon_patch: Path, output: Path
) -> None:
    git = ["git", "-C", str(upstream)]
    actual = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise ValueError(f"QinCompat requires {revision}, but Lake resolved {actual}")

    output.mkdir(parents=True, exist_ok=True)
    # Keep temporary files on the output filesystem so replacement is atomic.
    with tempfile.TemporaryDirectory(dir=output) as directory:
        stage = Path(directory)
        subprocess.run(["git", "init", "--quiet", str(stage)], check=True)
        geometry = {Path(UPSTREAM_NAMESPACE) / leaf for leaf in GEOMETRY_LEAVES}
        for path in geometry:
            read_pinned(git, revision, path, stage)
        topology = module_closure(git, revision, stage)
        for compat_patch in (patch, euler_patch, polygon_patch):
            subprocess.run(
                ["git", "apply", "--no-index", str(compat_patch.resolve())], cwd=stage, check=True
            )
        for path in sorted(geometry | topology):
            leaf = path.relative_to(UPSTREAM_NAMESPACE)
            source = stage / path
            notice = (
                "/- Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.\n"
                f"From qinz1yang/differential-geometry at {revision}, {path.as_posix()}.\n"
                "Modified by LeanGeometry for Lean module and export visibility. -/\n"
            )
            text = source.read_text()
            if path in topology:
                text = module_mode(text)
            content = (notice + text).encode()
            dest = output / COMPAT_NAMESPACE / leaf
            if not dest.exists() or dest.read_bytes() != content:
                dest.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(content)
                source.replace(dest)

        # Older build directories contain our retired conflicting generated leaf.
        # The pinned upstream checkout and tracked sources are never touched.
        retired = output / COMPAT_NAMESPACE / "Geometry/Connection/Trivial.lean"
        if retired.is_file() and retired.read_text().startswith(
            "/- Copyright 2026 The DifferentialGeometry contributors."
        ):
            retired.unlink()


if __name__ == "__main__":
    upstream, revision, patch, euler_patch, polygon_patch, output = sys.argv[1:]
    prepare(Path(upstream), revision, Path(patch), Path(euler_patch), Path(polygon_patch), Path(output))
