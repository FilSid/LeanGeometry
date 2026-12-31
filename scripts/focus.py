"""Read the project skill and role instructions, a handoff, one item or selected sections."""
import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def prose(lines):
    """Keep original line numbers, skipping literal examples in Markdown fences."""
    fence = None
    for i, line in enumerate(lines):
        if fence:
            if fence.fullmatch(line.rstrip()):
                fence = None
        elif start := re.match(r" {0,3}(`{3,}|~{3,})", line):
            mark = start[1]
            fence = re.compile(r" {0,3}" + mark[0] + "{%d,}" % len(mark))
        else:
            yield i, line


def headings(lines):
    for i, line in prose(lines):
        if h := re.match(r" {0,3}(#{1,6})[ \t]+(.+)", line):
            yield i, len(h[1]), re.sub(r"[ \t]+#+$", "", h[2].rstrip())


def select(path, titles, *, shallow=False):
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    return sections(path, lines, titles, shallow=shallow)


def sections(path, lines, titles, *, shallow=False):
    index = list(headings(lines))
    if not titles:
        return "\n".join(f"{i+1}  {title}" for i, _, title in index)
    spans = []
    for title in titles:
        matches = [(i, depth) for i, depth, name in index if name == title]
        if len(matches) != 1:
            raise ValueError(f"{path}: expected one heading {title!r}, found {len(matches)}")
        begin, level = matches[0]
        end = next((i for i, depth, _ in index if i > begin and (shallow or depth <= level)), len(lines))
        if not any(lo <= begin and end <= hi for lo, hi in spans):
            spans = [(lo, hi) for lo, hi in spans if not begin <= lo < end]
            spans.append((begin, end))
    return "\n\n".join("".join(lines[lo:hi]).rstrip() for lo, hi in spans)


def linked(roadmap, current, label):
    """Only follow a named local section explicitly linked by Current task."""
    text = "\n".join(line for _, line in prose(current.splitlines()))
    links = re.findall(r"\[" + re.escape(label) + r"\]\(([^)]+)\)", text)
    if not links:
        return None
    if len(links) != 1:
        raise ValueError(f"expected one [{label}] link in Current task")
    file, _, fragment = links[0].partition("#")
    base = roadmap.resolve().parent
    path = (base / file).resolve() if file else roadmap.resolve()
    if not fragment or not path.is_relative_to(base) or path.suffix != ".md":
        raise ValueError(f"invalid local section link {links[0]}")
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    titles = [t for _, _, t in headings(lines)
              if re.sub(r"[^\w -]", "", t.lower()).replace(" ", "-") == fragment]
    if len(titles) != 1:
        raise ValueError(f"missing or ambiguous heading in {links[0]}")
    return path, sections(path, lines, titles)


def entries(section, item):
    """Select an exact table key or a complete top-level bullet with continuations."""
    matches = []
    lines = section.splitlines()
    for i, line in prose(lines):
        if re.match(r"^\|\s*" + re.escape(item) + r"\s*\|", line):
            start = i
            while start and lines[start - 1].startswith("|"):
                start -= 1
            header = lines[start:start + 2]
            if i >= start + 2 and re.fullmatch(r"\|(?:\s*:?-+:?\s*\|)+\s*", header[1]):
                matches.append("\n".join([*header, line]))
            else:
                matches.append(line)
        if re.match(r"^[-*+] (?:\*\*)?" + re.escape(item) + r"(?=[,:* ]|\. |$)", line):
            end = i + 1
            while end < len(lines) and lines[end].startswith("  "):
                end += 1
            matches.append("\n".join(lines[i:end]))
    return matches


def assignment(roadmap, current, item):
    hits = entries(current, item)
    if not hits and (saved := linked(roadmap, current, "entry points")):
        _, section = saved
        hits = entries(section, item)
        if hits:
            hits[0] = "Saved proposal only. Recheck before use.\n" + hits[0]
    if len(hits) != 1:
        raise ValueError(f"no unique entry for {item} in Current task or its entry points")
    return hits[0]


def focus(roadmap, current_only=False, item=None, *, worker=False):
    lines = roadmap.read_text(encoding="utf-8").splitlines(keepends=True)

    def required(title):
        block = sections(roadmap, lines, [title])
        if not block.partition("\n")[2].strip():
            raise ValueError(f"{roadmap}: empty {title}")
        return block

    current = required("Current task")
    parts = []
    if not item and not worker:
        # Topic handoffs keep the stable goal outside the replaceable checkpoint.
        # Standalone notes such as roadmap/p8-architecture.md have one live section.
        reminder = current
        if roadmap.name == "Roadmap.md":
            goal = required("Research goal")
            if not all(block.lstrip().startswith("## ") for block in (goal, current)):
                raise ValueError(f"{roadmap}: use ## Research goal and ## Current task as peers")
            reminder = f"{goal}\n\n{current}"
            if len(reminder.encode()) > 1600:
                print(f"{roadmap}: long handoff. Move background to sibling sections. "
                      "Keep all constraints. Showing both sections in full.", file=sys.stderr)
        parts.append(f"{roadmap.name}\n{reminder}")
    if not current_only and (worker or not item):
        labels = ["local checks"] if worker else ["restart sequence", "local checks"]
        for label in labels:
            if section := linked(roadmap, current, label):
                path, text = section
                if not any(text in part for part in parts):
                    parts.append(f"{path.name}\n{text}")
    if item:
        parts.append(assignment(roadmap, current, item))
    return "\n\n".join(parts)


def brief(role, topic=None, item=None):
    """Compose the existing sources. A blind reviewer takes no topic inputs."""
    if role == "reviewer" and (topic is not None or item is not None):
        raise ValueError("independent review starts without a topic or assignment record")
    if item is not None and (role != "worker" or topic is None):
        raise ValueError("a worker item requires a topic")
    skill = ROOT / ".agents/skills/geometry-research/SKILL.md"
    parts = [f"{skill.relative_to(ROOT)}\n{skill.read_text(encoding='utf-8').strip()}"]
    guidance = {
        "reviewer": ("docs/acceptance.md", "Independent source review"),
        "lead": ("roadmap/agent-workflow.md", "P2.4 Coordinate around mathematical statements"),
    }
    if role in guidance:
        file, title = guidance[role]
        parts.append(file + "\n" + select(ROOT / file, [title], shallow=True))
    if topic is not None:
        roadmap = topic / "Roadmap.md" if topic.is_dir() else topic
        parts.append(focus(roadmap, item=item, worker=role == "worker"))
    return "\n\n".join(filter(None, parts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, help="topic directory (resume) or Markdown file (list headings)")
    parser.add_argument("heading", nargs="*", help="exact ATX heading title, including any markup")
    parser.add_argument("--role", choices=["lead", "worker", "reviewer"],
                        help="read the project skill and role instructions after AGENTS.md")
    parser.add_argument("--shallow", action="store_true", help="stop at the first subheading of each named section")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--current", action="store_true", help="reread the goal and current task after compression")
    mode.add_argument("--resume", action="store_true", help="also read the restart sequence and local checks")
    mode.add_argument("--item", help="one active assignment or linked saved proposal, e.g. T12")
    args = parser.parse_args()
    if args.heading and (args.role or args.current or args.resume or args.item is not None):
        parser.error("choose either explicit headings or a workflow mode")
    if args.shallow and not args.heading:
        parser.error("--shallow requires an explicit heading")
    if args.role and (args.current or args.resume):
        parser.error("choose either --role or a direct handoff command")
    if args.item is not None and not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", args.item):
        parser.error("expected a single item identifier")
    try:
        if args.role:
            print(brief(args.role, args.file, args.item))
            return
        path = args.file or Path("Roadmap.md")
        directory = path.is_dir()
        if directory:
            path = path / "Roadmap.md"
        if args.current or args.resume or args.item or not args.file or (directory and not args.heading):
            print(focus(path, args.current, args.item))
        else:
            print(f"{path.name}\n{select(path, args.heading, shallow=args.shallow)}")
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
