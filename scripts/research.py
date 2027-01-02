#!/usr/bin/env python3
"""Run at the root of a trusted checkout on macOS or Linux (including WSL2).

  python3 scripts/research.py setup [--prepared] [TARGET ...]
  python3 scripts/research.py doctor
  python3 scripts/research.py build TARGET ... | check FILE | audit FILE [ARGS ...]
  python3 scripts/research.py index [--scope branch|upstream|both]
  python3 scripts/research.py search [--help | find ... | show ... | ...]
  python3 scripts/research.py serve | status | stop
  python3 scripts/research.py errors|preview|verify|identity FILE
  python3 scripts/research.py goal|hover FILE:LINE:COLUMN
  python3 scripts/research.py type MODULE NAME

Draft paths are relative to .research/drafts. See docs/research-setup.md.
"""
from contextlib import contextmanager
import os
from pathlib import Path
import shutil
import signal
import subprocess as sp
import sys

if sys.platform not in ("linux", "darwin"):
    sys.exit("Use macOS or Linux. On Windows open the checkout inside WSL2 Ubuntu.")
import fcntl

TOOLS = Path(__file__).resolve().parent / "tools"
STATE = Path(".lake/research")
READY = STATE / "ready"
DRAFTS = Path(".research/drafts")
TURBO = STATE / "megalurbo"
SEARCH = STATE / "megaloogle"
DRAFT_COMMANDS = {"errors", "preview", "goal", "hover", "verify", "identity"}


def environment():
    # A fork must not inherit another project's Lean paths, clients or index.
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_OVERRIDE_LEAN",
                "ELAN_TOOLCHAIN", "MEGALURBO_LEAF_ROOT", "MEGALOOGLE_DIR",
                "MEGALOOGLE_LEAN", "LEAN_GEOMETRY_LEAN", "LEAN_GEOMETRY_BUILD",
                "MATHLIB_CACHE_GET_URL", "MATHLIB_CACHE_BASE_URL", "MATHLIB_CACHE_FROM",
                "MATHLIB_CACHE_REPO_SCOPE"):
        env.pop(key, None)
    env["MEGALURBO_HOME"] = str(STATE.absolute())
    return env


@contextmanager
def workspace(write):
    """Keep Lake writers out for the entire lifetime of both owners."""
    if Path(".lake").is_symlink() or Path(".lake/build").is_symlink() or STATE.is_symlink():
        raise ValueError("Each checkout needs its own .lake, build and research directories")
    STATE.mkdir(mode=0o700, parents=True, exist_ok=True)
    with (STATE / "workspace").open("a") as lock:
        try:
            fcntl.flock(lock, (fcntl.LOCK_EX if write else fcntl.LOCK_SH) | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("Workspace busy. Finish requests and stop the session before writing.") from None
        yield


def online():
    try:
        with READY.open() as lock:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except FileNotFoundError:
        return False
    except BlockingIOError:
        return True
    return False


def lean_path(env):
    return sp.check_output(["lake", "--no-cache", "env", "printenv", "LEAN_PATH"],
                           env=env, text=True).rstrip("\n")


def prerequisites(env, install):
    missing = [cmd for cmd in ("git", "elan", "cargo", "rustc", "cc") if not shutil.which(cmd)]
    if missing or sys.version_info < (3, 11):
        raise ValueError(f"Need Python 3.11+ and {', '.join(missing) or 'the build tools'}. "
                         "See docs/research-setup.md")
    pin = Path("lean-toolchain").read_text().strip()
    if pin != "leanprover/lean4:v4.36.0":
        raise ValueError(f"Unsupported Lean pin {pin}")
    home = Path(env.get("ELAN_HOME", Path.home() / ".elan"))
    bin_dir = home / "toolchains/leanprover--lean4---v4.36.0/bin"
    if install and not (bin_dir / "lean").is_file():
        sp.run(["elan", "toolchain", "install", pin], check=True, env=env)
    for exe in ("lean", "lake", "lean-beam-mcp"):
        if not os.access(bin_dir / exe, os.X_OK):
            raise ValueError(f"Missing {exe} for {pin}. Run setup or repair the Elan installation.")
    for exe in ("lean", "lake"):
        chosen = sp.check_output(["elan", "which", exe], text=True, env=env).strip()
        if not (bin_dir / exe).samefile(chosen):
            raise ValueError(f"Elan override differs from {pin}")
    if Path("LeanGeometry.lean").exists():
        sp.run([sys.executable, "scripts/check_dependency_lock.py"], check=True, env=env)
        sp.run([sys.executable, "scripts/check_independent.py", "--compiler-only"], check=True, env=env)
    rust = sp.check_output(["rustc", "--version"], text=True, env=env).split()[1]
    if tuple(map(int, rust.split(".")[:2])) < (1, 91):
        raise ValueError(f"Rust {rust} is too old. Install Rust 1.91 or newer.")
    print(f"{sys.platform}, Python {sys.version.split()[0]}, Rust {rust}, {pin}", flush=True)


def setup(env, args):
    prepared = args[:1] == ["--prepared"]
    targets = args[1:] if prepared else args
    prerequisites(env, install=not prepared)
    for exe in (SEARCH, TURBO):
        source = TOOLS / exe.name
        sp.run(["cargo", "build", "--release", "--locked", "--offline", "--target-dir", "target"],
               cwd=source, check=True, env=env)
        temp = exe.with_suffix(".new")
        shutil.copy(source / "target/release" / exe.name, temp)
        sp.run([temp, "--version"], check=True, env=env)
        temp.replace(exe)
    DRAFTS.parent.mkdir(mode=0o700, exist_ok=True)
    if not DRAFTS.exists():
        sp.run([TURBO, "scratch", DRAFTS], check=True, env=env)
    if not targets and Path(".lake/megalurbo.incomplete").exists():
        raise ValueError("Repair the interrupted build with the same targets first")
    if not prepared:
        sp.run(["lake", "exe", "mathlib/cache", "--cache-from=master", "get"], check=True, env=env)
    if targets:
        sp.run([TURBO, "build", "--mixed", *targets], check=True, env=env)
    sp.run([SEARCH, "build"], check=True, env=env)


def doctor(env):
    prerequisites(env, install=False)
    for exe in (SEARCH, TURBO):
        sp.run([exe, "--version"], check=True, env=env)
    if not (DRAFTS / "lean-toolchain").is_file() or not lean_path(env):
        raise ValueError("Missing drafts or Lean search path. Run setup.")
    # An exact lookup opens both indexes and checks their pins without a corpus scan.
    sp.run([SEARCH, "show", "LeanGeometry"], env=env, check=True, stdout=sp.DEVNULL)
    print("Local tools and search paths ready. Session", "ready" if online() else "off")


@contextmanager
def owner(root, env):
    turbo = TURBO.absolute()
    proc = sp.Popen([turbo, "serve"], cwd=root, env=env, stdout=sp.PIPE)
    started = False
    try:
        started = proc.stdout.readline().strip() == b"ready"
        if not started:
            raise ValueError(f"Cannot start Megalurbo in {root}")
        yield proc
    finally:
        # A duplicate startup must never stop the other session.
        if proc.poll() is None:
            if not started or sp.run([turbo, "stop"], cwd=root, env=env).returncode:
                proc.terminate()
        proc.wait()
        proc.stdout.close()


def serve(env):
    if online():
        raise ValueError("Session already running")
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    env["LEAN_PATH"] = lean_path(env)
    with READY.open("a") as ready, owner(".", env) as query, owner(DRAFTS, env) as draft:
        (STATE / "path").write_text(env["LEAN_PATH"])
        fcntl.flock(ready, fcntl.LOCK_EX | fcntl.LOCK_NB)
        print("ready", flush=True)
        pid, status = os.wait()
        exited = query if pid == query.pid else draft
        exited.returncode = os.waitstatus_to_exitcode(status)
        return exited.returncode


def main(args):
    if not args or args[0] in ("--help", "help"):
        print(__doc__)
        return 0
    if not Path("lean-toolchain").is_file():
        raise ValueError("Run from the checkout root")
    command, *rest = args
    env = environment()
    if args == ["status"]:
        print("ready" if online() else "off")
        return 0
    if args == ["stop"]:
        if online():
            with READY.open() as ready:
                sp.run([TURBO, "stop"], env=env, check=True)
                fcntl.flock(ready, fcntl.LOCK_SH)
        return 0
    if command == "setup":
        with workspace(True):
            setup(env, rest)
        return 0
    if args == ["doctor"] and not TURBO.is_file():
        prerequisites(env, install=False)
    if not TURBO.is_file() or not SEARCH.is_file():
        raise ValueError("Run python3 scripts/research.py setup first")
    with workspace(command in ("build", "index")):
        if command == "build":
            return sp.call([TURBO, "build", "--mixed", *rest], env=env)
        if Path(".lake/megalurbo.incomplete").exists():
            raise ValueError("Incomplete build. Repair the same targets before continuing.")
        if args == ["doctor"]:
            doctor(env)
            return 0
        if command == "index":
            return sp.call([SEARCH, "build", *rest], env=env)
        if args == ["serve"]:
            return serve(env)
        if command == "search":
            if rest[:1] == ["build"]:
                raise ValueError("Use index to rebuild")
            if not {"match", "--match", "--full"}.isdisjoint(rest):
                env["MEGALOOGLE_LEAN"] = str(TURBO.absolute())
            else:
                return sp.call([SEARCH, *rest], env=env)
        elif command in DRAFT_COMMANDS or command == "type":
            if not online():
                raise ValueError("Start python3 scripts/research.py serve first")
        elif command not in ("check", "audit"):
            raise ValueError(__doc__)
        env["LEAN_PATH"] = (STATE / "path").read_text() if online() else lean_path(env)
        if command == "search":
            return sp.call([SEARCH, *rest], env=env)
        return sp.call([TURBO.absolute(), *args], env=env, cwd=DRAFTS if command in DRAFT_COMMANDS else ".")


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, sp.CalledProcessError) as error:
        sys.exit(f"research: {error}")
