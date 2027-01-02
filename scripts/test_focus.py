"""One Markdown source of truth for topic recovery and focused assignments."""
from contextlib import redirect_stderr, redirect_stdout
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import focus
else:
    import focus


class FocusTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        self.file = self.root / "Roadmap.md"
        self.goal = "## Research goal\nPreserve the given limit.\n"
        self.file.write_text(self.goal + "## Current task\n[restart sequence](Notes.md#restart)\n"
                             "[entry points](Notes.md#open-work)\n| T12 | caller |\n"
                             "~~~\n## Not a heading\n| T12 | sample |\n~~~\n"
                             "## Old\n| T14 | historical |\n")
        (self.root / "Notes.md").write_text(
            "## Restart\nPINS\n## Open work\n* **T13, test.**\n  detail\n* **T130, next.**\n## Old\nOLD")

    def output(self, *args):
        with patch.object(sys, "argv", ["focus", *map(str, args)]), redirect_stdout(io.StringIO()) as out:
            focus.main()
        return out.getvalue()

    def test_modes(self):
        self.assertEqual(self.output("--resume", self.file), self.output(self.root))
        self.assertIn("PINS", self.output(self.root))
        self.assertNotIn("PINS", self.output("--current", self.root))
        self.assertEqual(self.output("--item", "T12", self.file).strip(), "| T12 | caller |")
        self.assertIn("detail", self.output("--item", "T13", self.root))
        self.assertNotIn("next", self.output("--item", "T13", self.root))
        with self.assertRaises(ValueError):
            focus.focus(self.file, item="T14")
        self.assertIn("3  Current task", self.output(self.file))
        self.assertNotIn("Not a heading", self.output(self.file))
        self.assertIn("historical", self.output(self.file, "Old"))

    def test_each_recovery_reads_goal_and_latest_checkpoint(self):
        for task in ("Run client A.", "Client A passed. Check B."):
            live = self.goal + "\n## Current task\n" + task + "\n"
            self.file.write_text(live + "## History\nold instructions\n")
            for source in (self.root, self.file):
                self.assertEqual(self.output("--current", source), "Roadmap.md\n" + live)
            self.assertIn(live, self.output("--role", "lead", self.root))
            self.assertIn(live, self.output("--resume", self.root))

    def test_checked_interface_is_on_demand_and_is_not_an_assignment(self):
        before = self.output("--current", self.root)
        self.file.write_text(self.file.read_text() + "\n## Verified interfaces\n"
                             "### T12\nUse a common index.\n### T120\nOther interface.\n")
        self.assertEqual(self.output("--current", self.root), before)
        self.assertNotIn("Use a common index.", self.output("--role", "lead", self.root))
        self.assertEqual(self.output(self.root, "T12"), "Roadmap.md\n### T12\nUse a common index.\n")
        self.assertEqual(self.output("--item", "T12", self.root).strip(), "| T12 | caller |")
        with self.assertRaises(ValueError):
            focus.focus(self.file, item="T120")

    def test_long_handoff_warns_without_truncating(self):
        full = self.goal + "\n## Current task\n" + "ε" * 810 + "\nKeep the same radius.\n"
        self.file.write_text(full)
        with redirect_stderr(io.StringIO()) as notes:
            self.assertEqual(self.output("--current", self.root), "Roadmap.md\n" + full)
        self.assertIn("long handoff", notes.getvalue())

    def test_no_partial_handoff(self):
        task = "## Current task\nCheck B.\n"
        for contents in (task, self.goal, "## Research goal\n\n" + task,
                         self.goal + "## Current task\n\n## Old\nold",
                         self.goal * 2 + task, self.goal + task * 2, self.goal + "#" + task):
            self.file.write_text(contents)
            with self.subTest(contents=contents), redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit) as err:
                self.output("--current", self.file)
            self.assertEqual(err.exception.code, 2)

    def test_standalone_note(self):
        note = self.root / "Architecture.md"
        note.write_text("## Current task\nstandalone\n## History\nold\n")
        self.assertEqual(self.output("--current", note), "Architecture.md\n## Current task\nstandalone\n")

    def test_no_handoff_and_fenced_example(self):
        self.file.write_text(self.goal + "## Current task\nlive\n~~~\n[restart sequence](Missing.md#old)\n~~~\n## Old\nold")
        self.assertIn("live", focus.focus(self.file))
        self.assertNotIn("\nold", focus.focus(self.file))

    def test_role_boundaries(self):
        self.file.write_text(self.file.read_text().replace("## Current task", "## Current task\n"
                             "candidate and earlier verdicts\n[local checks](Notes.md#local)"))
        with (self.root / "Notes.md").open("a") as notes:
            notes.write("\n## Local\nstrict wrapper\n")
        lead = self.output("--role", "lead", self.root)
        worker = self.output("--role", "worker", "--item", "T13", self.root)
        direct = self.output("--role", "worker", self.file)
        self.assertIn("## P2.4", lead)
        self.assertIn("PINS", lead)
        self.assertIn("candidate and earlier verdicts", lead)
        self.assertIn("Saved proposal only", worker)
        self.assertTrue(worker.startswith(direct))
        self.assertIn("detail", worker)
        self.assertNotIn("detail", direct)
        for result in (worker, direct):
            for excluded in ("## P2.4", "PINS", "T12", "T130", "Research goal", "earlier verdicts\n[local checks]"):
                self.assertNotIn(excluded, result)
        for result in (worker, direct, lead):
            self.assertEqual(result.count("strict wrapper"), 1)
            self.assertEqual(result.count("name: geometry-research"), 1)
        self.assertNotIn("strict wrapper", self.output("--current", self.file))
        self.assertNotIn("strict wrapper", self.output("--item", "T12", self.root))

    def test_blind_review_does_not_open_topic(self):
        with patch.object(focus, "focus", side_effect=AssertionError("read topic")):
            reviewer = self.output("--role", "reviewer")
            self.assertIn("### Independent source review", reviewer)
            self.assertNotIn("### Comparing the statement", reviewer)
            self.assertNotIn("P2.4 Coordinate", reviewer)
            for args in ((self.root,), ("--item", "T12"), ("--resume",),
                         ("--current",), ("--item", "T13", self.file)):
                with self.subTest(args=args), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                    self.output("--role", "reviewer", *args)

    def test_shallow(self):
        self.file.write_text("# Parent\nFirst\n### Child\nMore\n## Other\nLast\n")
        self.assertIn("More", self.output(self.file, "Parent"))
        part = self.output("--shallow", self.file, "Parent", "Other")
        self.assertIn("First", part)
        self.assertIn("Last", part)
        self.assertNotIn("More", part)
        self.assertEqual(self.output(self.file, "Parent", "Child"), self.output(self.file, "Parent"))
        self.assertEqual(self.output(self.file, "Child", "Parent"), self.output(self.file, "Parent"))

    def test_nested_shared_instructions_appear_once(self):
        self.file.write_text(self.goal + "## Current task\n[restart sequence](Notes.md#start)\n"
                             "[local checks](Notes.md#checks)\n")
        (self.root / "Notes.md").write_text("## Start\nlead only\n### Checks\ngate\n")
        self.assertEqual(self.output("--resume", self.file).count("gate"), 1)
        self.assertNotIn("lead only", self.output("--role", "worker", self.file))

    def test_worker_keeps_column_meanings_without_siblings(self):
        self.file.write_text("## Current task\n| ID | Given | Need |\n| --- | :--- | ---: |\n"
                             "| T120 | unrelated | other |\n| T12 | A | B |\n")
        row = self.output("--item", "T12", self.file)
        self.assertIn("Given | Need", row)
        self.assertIn("T12 | A | B", row)
        self.assertNotIn("unrelated", row)

    def test_invalid_or_duplicate(self):
        for content in ("[restart sequence](../private.md#old)", "## Current task",
                        "[restart sequence](Notes.md#missing)"):
            self.file.write_text(self.goal + "## Current task\n" + content)
            with self.assertRaises(ValueError):
                focus.focus(self.file)
        self.file.write_text("## Current task\n* T1.1 do\n* T1.1 redo")
        for item in ("T1", "T1.1"):
            with self.assertRaises(ValueError):
                focus.focus(self.file, item=item)


if __name__ == "__main__":
    unittest.main()
