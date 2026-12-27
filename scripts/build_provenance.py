"""Record a strict build from empty outputs or a verified earlier build.

    python3 scripts/build_provenance.py NEW_DIR [--reuse PRIOR_DIR]

Run in a clean, trusted checkout with the locked package sources present.
Review the logs, then put the record.json SHA-256 in NEW_DIR/approved.sha256.
Retain the earlier records beside NEW_DIR if reusing their products.
"""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

COMMANDS = (
    ("lake", "build", "--wfail"),
    ("lake", "test", "--wfail"),
    ("python3", "scripts/check_external.py", "--build"),
)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


@contextmanager
def isolated():
    with tempfile.TemporaryDirectory() as temp:
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("MATHLIB_CACHE_", "LAKE_CACHE_"))
               and k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"}}
        env.update(LAKE_NO_CACHE="1", LAKE_ARTIFACT_CACHE="false", MATHLIB_NO_CACHE_ON_UPDATE="1",
                   LAKE_CACHE_DIR=temp + "/lake", MATHLIB_CACHE_DIR=temp + "/mathlib")
        yield env
        if any(p.is_file() for p in Path(temp).rglob("*")):
            raise ValueError("Unexpected cache contents. Investigate the restore and rebuild in isolation.")


def inputs(root, env):
    def read(directory, *args):
        return subprocess.check_output(args, cwd=directory, env=env, text=True).strip()

    def clean(directory):
        if read(directory, "git", "status", "--porcelain", "--untracked-files=all"):
            raise ValueError(f"Dirty source at {directory}. Start from a clean checkout.")
        return read(directory, "git", "rev-parse", "HEAD")

    revision = clean(root)
    compiler = read(root, "lean", "--githash")
    if compiler != json.loads((root / "docs/upstreams.json").read_text())["project"]["lean_revision"]:
        raise ValueError("Wrong Lean compiler. Restore the pinned distribution.")
    lock = root / "lake-manifest.json"
    manifest = json.loads(lock.read_text())
    dirs = [root]
    for pkg in manifest["packages"]:
        if pkg["type"] == "git":
            directory = root / manifest["packagesDir"] / pkg["name"]
            if clean(directory) != pkg["rev"]:
                raise ValueError(f"Restore the locked revision of {pkg['name']}.")
        else:
            directory = root / pkg["dir"]
        dirs.append(directory)
    return dict(revision=revision, tree=read(root, "git", "rev-parse", "HEAD^{tree}"),
                compiler=compiler, distribution=read(root, "lean", "--version"),
                toolchain=sha(root / "lean-toolchain"), manifest=sha(lock)), dirs


def snapshot(root, dirs):
    """Cover local and pinned artifacts, including Lake configuration and traces."""
    def fail(error):
        raise error

    outputs = {}
    seen = set()
    for directory in dirs:
        for name in ("build", "config"):
            base = directory / ".lake" / name
            if not base.exists():
                continue
            for folder, _, files in os.walk(base, followlinks=True, onerror=fail):
                # A build tree can be on a separate volume. Do not skip linked products.
                stat = os.stat(folder)
                identity = stat.st_dev, stat.st_ino
                if identity in seen:
                    raise ValueError(f"Overlapping build directories or cycle at {folder}.")
                seen.add(identity)
                for filename in files:
                    path = Path(folder) / filename
                    outputs[path.relative_to(root).as_posix()] = sha(path)
    return outputs


def header(info, command):
    return (json.dumps(dict(inputs=info, command=list(command)), sort_keys=True) + "\n").encode()


def check_diagnostics(text):
    # Match Lake and Mathlib event lines. Legitimate declarations can mention caches.
    if re.search(r"(?im)^(?:error:|warning:|Build failed\b|"
                 r"[^\w\n]*\[\d+/\d+\] (?:Fetched|Unpacked) |"
                 r"(?:(?:info|trace): )?(?:[\w./-]+: )?"
                 r"(?:download(?:ing|ed) (?:artifact|archive|cache|build outputs|all|\d+)|attempting to download|"
                 r"(?:already )?decompress(?:ed|ing) (?:in|\d+)|restor(?:ed|ing) (?:artifact|cache)|"
                 r"using cache from|fetching (?:cache|build)|cache hit)\b)", text):
        raise ValueError("Unexpected cache activity or diagnostic. Inspect the log and rebuild in isolation.")


def check_lake_compiler(root, env, info):
    # 'lake env' can materialize configuration, so validate preexisting files first.
    for option, key in (("--githash", "compiler"), ("--version", "distribution")):
        result = subprocess.run(["lake", "env", "lean", option], cwd=root, env=env,
                                text=True, capture_output=True, check=True)
        check_diagnostics(result.stderr)
        if result.stdout.strip() != info[key]:
            raise ValueError(f"Lake compiler {option} disagrees with the pinned Lean. Check environment overrides.")


def step(directory, i, info, command):
    path = directory / f"{i}.log"
    raw = path.read_bytes()
    head = header(info, command)
    if not raw.startswith(head) or not raw.endswith(b"\nExit 0\n"):
        raise ValueError(f"{path}: missing strict command, input identity or successful exit.")
    body = raw[len(head):-len(b"\nExit 0\n")].decode("utf-8")
    if re.search(r"(?m)^Exit -?\d+$", body):
        raise ValueError(f"{path}: multiple exit records in one producer log.")
    check_diagnostics(body)
    if i == 0 and not re.search(r"Build completed successfully \([1-9]\d* jobs?\)\.$", body.rstrip()):
        raise ValueError(f"{path}: missing successful Lake build summary.")
    # The pinned Lake test driver can be silent on a warm run. Require its exact exit frame.
    if i == 2 and not re.search(r"Checked \d+ source maps and \d+ maintained module records\.$", body.rstrip()):
        raise ValueError(f"{path}: missing external build summary.")
    return dict(command=list(command), exit=0, sha256=hashlib.sha256(raw).hexdigest())


def unique_fields(pairs):
    result = dict(pairs)
    if len(pairs) != len(result):
        raise ValueError("Contradictory build record (duplicate field).")
    return result


def reviewed(directory, info):
    """Recheck the approved producer chain, including logs of every incremental input."""
    expected = None
    seen = set()
    while True:
        raw = (directory / "record.json").read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        decision = (directory / "approved.sha256").read_text().strip()
        if digest != decision or (expected and digest != expected) or digest in seen:
            raise ValueError(f"{directory}: missing, conflicting or stale build approval.")
        data = json.loads(raw, object_pairs_hook=unique_fields)
        if not isinstance(data, dict) or set(data) != {*info, "products", "steps", "parent"}:
            raise ValueError(f"{directory}: incomplete producer record.")
        if seen:
            info = dict(info, revision=data["revision"], tree=data["tree"])
        if any(data[key] != value for key, value in info.items()):
            raise ValueError(f"{directory}: wrong producer revision, tree, lock or toolchain.")
        steps = [step(directory, i, info, command) for i, command in enumerate(COMMANDS)]
        if data["steps"] != steps:
            raise ValueError(f"{directory}: strict production logs differ from the approved record.")
        if not isinstance(data["products"], dict) or not data["products"]:
            raise ValueError(f"{directory}: missing product digests.")
        if not seen:
            result = data["products"], digest
        seen.add(digest)
        parent = data["parent"]
        if parent is None:
            return result
        if (not isinstance(parent, dict) or set(parent) != {"name", "sha256"}
                or not isinstance(parent["name"], str) or parent["name"] in ("", ".", "..")
                or Path(parent["name"]).name != parent["name"]
                or not isinstance(parent["sha256"], str) or not re.fullmatch("[a-f0-9]{64}", parent["sha256"])):
            raise ValueError("Malformed incremental producer reference.")
        directory = directory.parent / parent["name"]
        expected = parent["sha256"]


def verify_parent(info, before, reuse, out):
    if reuse.resolve().parent != out.resolve().parent:
        raise ValueError("Keep prior evidence in a sibling directory.")
    prior = json.loads((reuse / "record.json").read_bytes(), object_pairs_hook=unique_fields)
    if not isinstance(prior, dict):
        raise ValueError("Missing prior build identity.")
    products, digest = reviewed(reuse, dict(info, revision=prior.get("revision"), tree=prior.get("tree")))
    for path, value in before.items():
        if products.get(path) != value:
            raise ValueError(f"{path}: unverified existing product. Rebuild in a clean checkout.")
    return dict(name=reuse.resolve().name, sha256=digest)


@contextmanager
def verified_build(root, directory, revision):
    """Check the product set and producer bytes on both sides of one issuance."""
    if directory is None:
        raise ValueError("Supply --provenance DIR. See docs/acceptance.md#build-provenance.")
    with isolated() as env:
        def verify():
            info, dirs = inputs(root, env)
            if info["revision"] != revision:
                raise ValueError("Producer approval must match the reviewed revision.")
            products, digest = reviewed(directory, info)
            if snapshot(root, dirs) != products:
                raise ValueError("Build products changed. Verify their producers or rebuild in isolation.")
            return digest, info

        digest, info = verify()
        check_lake_compiler(root, env, info)
        print("Build provenance record", revision, "SHA-256", digest, file=sys.stderr, flush=True)
        yield env
        if verify() != (digest, info):
            raise ValueError("Build approval changed during verification.")


def record(root, out, reuse):
    if out.resolve().is_relative_to(root.resolve()):
        raise ValueError("Choose a fresh record directory outside the checkout.")
    out.mkdir(mode=0o700)
    with isolated() as env:
        info, dirs = inputs(root, env)
        before = snapshot(root, dirs)
        parent = None
        if reuse:
            parent = verify_parent(info, before, reuse, out)
        elif before:
            raise ValueError(f"Unverified product {next(iter(before))}. Use a clean checkout or --reuse.")
        check_lake_compiler(root, env, info)
        steps = []
        for i, command in enumerate(COMMANDS):
            log = out / f"{i}.log"
            print("Running", *command, "in", root, "log", log, flush=True)
            with log.open("xb", buffering=0) as stream:
                stream.write(header(info, command))
                rc = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
                stream.write(f"\nExit {rc}\n".encode())
            print("Exit", rc, flush=True)
            if rc:
                raise ValueError(f"Build failed ({rc}), see {log}. Discard unverified outputs.")
            steps.append(step(out, i, info, command))
        check_lake_compiler(root, env, info)
        if inputs(root, env)[0] != info:
            raise ValueError("Build inputs changed during recording.")
        outputs = snapshot(root, dirs)
        if not outputs:
            raise ValueError("Build produced no artifacts.")
    path = out / "record.json"
    path.write_text(json.dumps(dict(**info, parent=parent, steps=steps, products=outputs), sort_keys=True))
    print("Review", out, "and approve record SHA-256", sha(path))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--reuse", type=Path)
    args = parser.parse_args()
    try:
        record(Path.cwd(), args.output, args.reuse)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"NOT READY. {error}")


if __name__ == "__main__":
    main()
