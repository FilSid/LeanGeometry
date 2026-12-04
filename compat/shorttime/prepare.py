"""Build a module locally from the locked ShortTime source without vendoring it."""

from pathlib import Path
import subprocess
import sys
import tempfile


def prepare(checkout: Path, revision: str, output: Path) -> None:
    git = ["git", "-C", str(checkout)]
    actual = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise ValueError(f"ShortTimeCompat requires {revision}, but Lake resolved {actual}")

    path = "ShortTime/Linear/Continuity.lean"
    source = subprocess.check_output([*git, "cat-file", "blob", f"{revision}:{path}"])
    header, separator, body = source.partition(b"\n\n")
    imports = header.splitlines()
    public_api = b"import Mathlib.Analysis.Normed.Operator.Basic"
    if not separator or public_api not in imports or not all(i.startswith(b"import ") for i in imports):
        raise ValueError(f"Unexpected import header in {path} at {revision}")
    visible = [b"public " + i if i == public_api else i for i in imports]
    content = (f"/- Generated locally from {path} at {revision}. -/\n".encode()
               + b"module\n\n" + b"\n".join(visible) + b"\n\npublic section\n\n" + body)

    dest = output / "ShortTimeCompat" / "Linear" / "Continuity.lean"
    if dest.is_file() and dest.read_bytes() == content:
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as directory:
        staged = Path(directory) / dest.name
        staged.write_bytes(content)
        staged.replace(dest)


if __name__ == "__main__":
    checkout, revision, output = sys.argv[1:]
    prepare(Path(checkout), revision, Path(output))
