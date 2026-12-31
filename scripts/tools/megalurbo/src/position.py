"""Positional queries on a synchronized Beam document.

Lean 4.36 returns tactic goals and native hover text. Bare terms may have
hover text but no goals. Neither endpoint gives a general pair of expected
and inferred types. Even a failing tactic can have an empty after-state.
Keep the enclosing sync diagnostics and status with the result.
"""


def query(tool, action, path, source, version, line, column):
    """One-based Unicode code points in, native zero-based UTF-16 ranges out."""
    if type(version) is not int or version < 1:
        raise ValueError("Expected a synchronized Beam version")
    lines = source.decode("utf-8").replace("\r\n", "\n").split("\n")
    if (type(line) is not int or not 1 <= line <= len(lines) or
            type(column) is not int or not 1 <= column <= len(lines[line - 1]) + 1):
        raise ValueError("Position outside document (one-based line and column)")
    prefix = lines[line - 1][:column - 1]
    character = len(prefix.encode("utf-16-le")) // 2

    def inspect(name, **options):
        # Beam verifies the requested version. Successful positional replies
        # currently echo only the workspace, checked by the MCP adapter.
        data = tool(name, path=path, version=version, line=line - 1,
                    character=character, **options)
        if not isinstance(data, dict) or "code" in data:
            raise ValueError(f"Invalid Beam {name} response")
        progress = data.get("document_progress")
        echoed = data.get("version", version)
        if (not isinstance(progress, dict) or progress.get("done") is not True or
                data.get("path", path) != path or type(echoed) is not int or echoed != version):
            raise ValueError(f"Stale or incomplete Beam {name} response")
        return data

    if action == "goal":
        states = {}
        for mode in ("before", "after"):
            goals = inspect("lean_goals", mode=mode).get("goals")
            if not isinstance(goals, list) or not all(
                    isinstance(g, dict) and isinstance(g.get("target"), str)
                    and isinstance(g.get("hyps"), list) for g in goals):
                raise ValueError("Invalid Beam goals")
            states[mode] = goals
        return states
    if action == "hover":
        hover = inspect("lean_hover")
        if "value" in hover and hover["value"] is None and "contents" not in hover:
            return {"contents": None}
        contents = hover.get("contents")
        if not isinstance(contents, dict) or not isinstance(contents.get("value"), str):
            raise ValueError("Invalid Beam hover")
        return {k: hover[k] for k in ("contents", "range") if k in hover}
    raise ValueError("Expected goal or hover")
