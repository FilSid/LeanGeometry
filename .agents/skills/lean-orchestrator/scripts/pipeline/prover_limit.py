#!/usr/bin/env python3
"""How many provers may run now: a measured function of the compile gate's waits, the load and memory.

    compile_report.py --since 30m --json | prover_limit.py --config limits.json
    prover_limit.py --config limits.json --report report.json [--load 0.9]

limits.json:
    {"levels": [{"provers": 22, "max_wait_p90_s": 10, "max_wait_over_run": 0.5, "max_load_per_core": 1.2},
                {"provers": 18, "max_wait_p90_s": 20, "max_wait_over_run": 0.8, "max_load_per_core": 1.5}],
     "floor": 14, "min_compiles": 20,
     "memory_cgroup": "/sys/fs/cgroup/user.slice/user-1000.slice"}

A level may also bound memory, measured in the cgroup the provers run in (`memory_cgroup`; on
systemd, the user's slice): "max_memory_used" (anonymous memory, `anon` of memory.stat, over the
tightest memory.high or memory.max of the cgroup and its ancestors; page cache is left out, since a
busy healthy cgroup fills its limit with cached .olean pages) and "max_memory_pressure" (the PSI
"full avg60" percentage of memory.pressure: the share of time every task was stalled on memory).
A level without these keys does not bound memory. Measure the cgroup, never the machine's free
memory: a per-user limit can be full, with the page cache squeezed out and tasks stalled most of
the time, while `free` shows tens of gigabytes available. A level that asks for memory does not
hold when the cgroup cannot be read or no ancestor has a finite limit (fail low, `floor`).

The first level whose bounds all hold wins. Return `floor` for an unreadable report, fewer
than `min_compiles` compiles in the window (default 20), missing or invalid wait measurements,
or a report showing no successful compiles. Load per core is the 5-minute load average over
the core count unless --load is given. Prints one integer. The launcher counts running provers
by exact session prefix and refuses to start one at or above this number.
"""
import argparse
import json
import math
import os
import sys


def _read(path: str) -> str:
    with open(path, encoding="utf-8") as f:
        return f.read()


def limit_bytes(cgroup: str) -> int | None:
    """The tightest finite memory.high / memory.max of `cgroup` and its ancestors, or None."""
    bounds, here = [], os.path.abspath(cgroup)
    while True:
        for name in ("memory.high", "memory.max"):
            try:
                text = _read(os.path.join(here, name)).strip()
            except OSError:
                continue
            if text != "max":
                bounds.append(int(text))
        parent = os.path.dirname(here)
        if parent == here or not os.path.exists(os.path.join(parent, "cgroup.controllers")):
            break
        here = parent
    return min(bounds) if bounds else None


def memory(cgroup: str | None) -> dict | None:
    """{"used": anon over the limit, "pressure": PSI full avg60 in percent}, or None if not measurable."""
    if not cgroup:
        return None
    try:
        stat = dict(line.split() for line in _read(os.path.join(cgroup, "memory.stat")).splitlines())
        anon = int(stat["anon"])
        bound = limit_bytes(cgroup)
        pressure = None
        for line in _read(os.path.join(cgroup, "memory.pressure")).splitlines():
            if line.startswith("full"):
                pressure = float(dict(f.split("=") for f in line.split()[1:])["avg60"])
        if not bound or pressure is None:
            return None
        return {"used": anon / bound, "pressure": pressure}
    except (OSError, ValueError, KeyError):
        return None


def _nonnegative(value: object) -> bool:
    """Accept finite JSON numbers, excluding booleans."""
    return (type(value) is int and value >= 0
            or type(value) is float and math.isfinite(value) and value >= 0)


def _usable_report(report: dict, minimum: int) -> bool:
    n = report.get("compiles")
    if type(n) is not int or n < max(1, minimum):
        return False
    if not all(_nonnegative(report.get(k)) for k in ("wait_p90_s", "wait_over_run")):
        return False
    # Older callers supply just the count and two waits. Check the extra evidence
    # when present in compile_report.py output, including all-failure windows.
    failed = report.get("failed", 0)
    if type(failed) is not int or not 0 <= failed < n:
        return False
    if "unique_successful_keys" in report:
        keys = report["unique_successful_keys"]
        if type(keys) is not int or not 1 <= keys <= n - failed:
            return False
    if "run_s" in report and (not _nonnegative(report["run_s"]) or report["run_s"] == 0):
        return False
    if "wait_s" in report and not _nonnegative(report["wait_s"]):
        return False
    if "failed_share" in report:
        share = report["failed_share"]
        if not _nonnegative(share) or share >= 1:
            return False
        # compile_report rounds this fraction to four decimal places.
        if "failed" in report and round(share, 4) != round(failed / n, 4):
            return False
    return True


def limit(cfg: dict, report: dict | None, load_per_core: float, mem: dict | None = None) -> int:
    floor = int(cfg["floor"])
    if not isinstance(report, dict) or not _usable_report(report, int(cfg.get("min_compiles", 20))):
        return floor
    if not _nonnegative(load_per_core):
        return floor
    p90, ratio = report["wait_p90_s"], report["wait_over_run"]
    if (not isinstance(mem, dict) or not all(_nonnegative(mem.get(k)) for k in ("used", "pressure"))
            or mem["pressure"] > 100):
        mem = None
    for level in cfg.get("levels", []):
        bounds_memory = "max_memory_used" in level or "max_memory_pressure" in level
        if bounds_memory and mem is None:
            continue                     # asked for, not measurable: this level does not hold
        if bounds_memory and (mem["used"] > level.get("max_memory_used", float("inf"))
                              or mem["pressure"] > level.get("max_memory_pressure", float("inf"))):
            continue
        if (p90 <= level["max_wait_p90_s"] and ratio <= level["max_wait_over_run"]
                and load_per_core <= level["max_load_per_core"]):
            return int(level["provers"])
    return floor


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", required=True)
    ap.add_argument("--report", default="-", help="compile_report.py --json output (default: stdin)")
    ap.add_argument("--load", type=float, help="load per core (default: measured)")
    ap.add_argument("--memory-used", type=float, help="fraction of the memory limit in use (default: measured)")
    ap.add_argument("--memory-pressure", type=float, help="PSI full avg60, percent (default: measured)")
    a = ap.parse_args(argv)
    with open(a.config, encoding="utf-8") as f:
        cfg = json.load(f)
    try:
        text = sys.stdin.read() if a.report == "-" else _read(a.report)
        report = json.loads(text)
    except (OSError, ValueError):
        report = None
    load = a.load if a.load is not None else os.getloadavg()[1] / (os.cpu_count() or 1)
    mem = memory(cfg.get("memory_cgroup"))
    if a.memory_used is not None or a.memory_pressure is not None:
        used = a.memory_used if a.memory_used is not None else (mem or {}).get("used")
        pressure = a.memory_pressure if a.memory_pressure is not None else (mem or {}).get("pressure")
        mem = None if used is None or pressure is None else {"used": used, "pressure": pressure}
    print(limit(cfg, report, load, mem))
    return 0


if __name__ == "__main__":
    sys.exit(main())
