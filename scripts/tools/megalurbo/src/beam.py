"""Pipelined stdio adapter to the bundled lean-beam-mcp. Embedded by beam.rs."""
import itertools
import json
import subprocess
import sys
import uuid
from collections import Counter, OrderedDict
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path.cwd()
WORKSPACE = {"root": str(ROOT)}
IDS = itertools.count(1)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def exchange(calls):
    """Distinct document requests may finish out of order. Never zip by arrival."""
    pending = {}
    for index, (method, params) in enumerate(calls):
        key = next(IDS)
        pending[key] = index
        print(json.dumps(dict(jsonrpc="2.0", id=key, method=method, params=params)), file=mcp.stdin)
    mcp.stdin.flush()
    while pending:
        line = mcp.stdout.readline()
        if not line:
            raise EOFError("Beam terminated before responding")
        reply = json.loads(line)
        if "method" in reply and "id" not in reply:
            continue
        require(reply.get("jsonrpc") == "2.0" and type(reply.get("id")) is int and
                reply["id"] in pending, "Mismatched Beam response")
        require("error" not in reply, "Beam RPC failed")
        yield pending.pop(reply["id"]), reply["result"]


def request(method, params, *, notify=False):
    if notify:
        print(json.dumps(dict(jsonrpc="2.0", method=method, params=params)), file=mcp.stdin, flush=True)
        return
    return next(exchange([(method, params)]))[1]


def tools(calls):
    packets = [("tools/call", {"name": name, "arguments": {"workspace": WORKSPACE, **args}})
               for name, args in calls]
    for i, result in exchange(packets):
        if result["isError"] is not False:
            method, args = calls[i]
            if method in ("lean_goals", "lean_hover"):
                code = result.get("structuredContent", {}).get("code", "unavailable")
                raise ValueError(f"{method} {code}. Check the tactic position and document version.")
            raise ValueError(f"Beam rejected {method} for {args.get('path', ROOT)}. "
                             "Discard the incomplete wave and check the imports and workspace.")
        content = result["structuredContent"]
        require(content["workspace"] == WORKSPACE, "Beam workspace mismatch")
        yield i, content


def tool(name, **args):
    return next(tools([(name, args)]))[1]


def diagnostics(result, name, version):
    require(result["path"] == name and result["version"] == version and
            result["document_progress"]["done"] is True, "Stale or incomplete Beam sync")
    report = result["diagnostics"]
    counts, items = report["counts"], report["items"]
    for item in items:
        uri = urlsplit(item["uri"])
        require(item["version"] == version and item["path"] == name and
                uri.scheme == "file" and not uri.netloc and unquote(uri.path) == str(ROOT / name),
                "Stale diagnostic")
    actual = Counter(item["severity"] for item in items)
    require(counts["total"] == len(items) and counts["unknown"] == 0 and
            actual == Counter({k: counts[k] for k in ("error", "warning", "information", "hint")}),
            "Incomplete Beam diagnostics")
    if counts["error"]:
        return "errors"
    require(result["readiness"]["save_ready"] is True, "Beam reports a blocked document")
    return "warnings" if counts["warning"] else "clean"


def initialize():
    hello = request("initialize", {"protocolVersion": "2025-11-25", "capabilities": {},
                                   "clientInfo": {"name": "megalurbo", "version": "0.3"}})
    require(hello["serverInfo"]["name"] == "lean-beam-mcp" and
            hello["protocolVersion"] == "2025-11-25", "Unsupported Beam handshake")
    request("notifications/initialized", {}, notify=True)


def serve(limit):
    initialize()
    docs = OrderedDict()
    session = uuid.uuid4().hex
    stream = sys.stdin.buffer
    revision = 0
    for header in iter(stream.readline, b""):
        # Single-frame requests are the existing watch transport. @N
        # introduces a bounded wave of N independent saved documents.
        count = int(header[1:]) if header.startswith(b"@") else 1
        require(1 <= count <= limit, "Invalid wave size")
        batch = {}
        for i in range(count):
            frame = stream.readline() if i or header.startswith(b"@") else header
            size, name = frame.removesuffix(b"\n").decode().split(" ", 1)
            source = stream.read(int(size))
            path = ROOT / name
            require(path.suffix == ".lean" and path.is_relative_to(ROOT) and
                    path.resolve(strict=True) == path and path.is_file() and name not in batch,
                    "Invalid or duplicate Beam document")
            require(len(source) == int(size) and path.read_bytes() == source, "Stale submission")
            batch[name] = (source, docs.pop(name, None))
        closing = []
        while len(docs) + count > limit:
            victim, _ = docs.popitem(last=False)
            closing.append(("lean_close", dict(path=victim)))
        if closing:
            for _, result in tools(closing):
                require(result["closed"] is True, "Could not close document")
        calls = [("lean_sync", dict(path=n, diagnostic_scope="all", diagnostics_in_result=True))
                 for n in batch]
        names = list(batch)
        for i, result in tools(calls):
            name = names[i]
            source, previous = batch[name]
            version = result["version"]
            require(type(version) is int and version > 0, "Bad Beam version")
            changed = previous is None or version > previous[1]
            if not changed:
                require(previous == (source, version), "Stale Beam version")
            status = diagnostics(result, name, version)
            require((ROOT / name).read_bytes() == source, "Document changed during preview")
            docs[name] = source, version
            revision += 1
            reply = dict(scope="preview", backend="lean-beam-mcp", session=session,
                         revision=revision, path=name, version=version, changed=changed,
                         status=status, diagnostics=result["diagnostics"])
            print(json.dumps(reply, separators=(",", ":")), flush=True)
        # Concurrent completion order must not change the eviction policy.
        for name in names:
            docs.move_to_end(name)
    if docs:
        require(tool("lean_drop_workspace")["dropped"] is True, "Could not drop Beam workspace")


if __name__ == "__main__":
    try:
        with subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True, encoding="utf-8") as mcp:
            serve(int(sys.argv[2]))
    except (OSError, ValueError, KeyError, TypeError, EOFError) as error:
        print(f"Beam preview failed: {error}", file=sys.stderr)
        sys.exit(1)
