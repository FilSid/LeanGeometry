"""Controls for the relocated lecture checks."""

from pathlib import Path
import unittest
from unittest.mock import patch

if __package__:
    from . import check_kawa as checks
else:
    import check_kawa as checks


class LectureTests(unittest.TestCase):
    def setUp(self):
        self.name = checks.WITNESS["Lecture"]
        self.modules = {"LeanGeometry.First", "LeanGeometry.Second"}
        self.proof = f"'{self.name}' depends on axioms: [Classical.choice,\n Quot.sound]\n"
        self.report = "".join(
            f"MODULE {m} 1\nAX {m} {self.name} [Quot.sound, Classical.choice]\n{self.proof}"
            for m in sorted(self.modules)) + f"EDGE {self.name} KAWA.input\n"

    def parse(self, report):
        return checks.parse("Lecture", self.modules, report)

    def test_physical_rows(self):
        rows, links = self.parse(self.report)
        self.assertEqual(set(rows), {(m, self.name) for m in self.modules})
        self.assertEqual(links, [(self.name, "KAWA.input")])
        with patch.object(checks, "lean", return_value=self.proof):
            checks.duplicates(rows, Path("."))

    def test_incomplete(self):
        for report in [
            self.report.replace("Second", "First"),
            self.report.replace("First 1", "First 0"),
            self.report.replace("AX LeanGeometry.Second", "AX LeanGeometry.First"),
            self.report.replace("AX ", "AX Extra ", 1),
            self.report.replace(self.proof, "", 1),
            self.report.replace("Classical.choice", "sorryAx"),
            self.report.replace("Classical.choice,", "", 1),
            self.report.replace("EDGE", "OMIT"),
            self.report + self.report.splitlines()[-1] + "\n",
            self.report + "EDGE KAWA.unrelated KAWA.input\n",
        ]:
            with self.subTest(report=report), self.assertRaises(ValueError):
                self.parse(report)

    def test_competing_providers(self):
        rows, _ = self.parse(self.report)
        for second in [self.proof + "different body", "", self.proof.replace("Quot.sound", "propext")]:
            with (self.subTest(second=second),
                  patch.object(checks, "lean", side_effect=[self.proof, second]),
                  self.assertRaises(ValueError)):
                checks.duplicates(rows, Path("."))

    def test_private_lecture_edges(self):
        parent = {"KAWA.main", "_private.Lecture.0.KAWA.helper"}
        rows = {("Lecture", n): [] for n in parent}
        rows["Integration", "child"] = []
        edge = ("child", "_private.Lecture.0.KAWA.helper")
        checks.check_links(rows, [edge], parent)
        for omitted in [[], [("child", "KAWA.main")], [edge, ("child", "unknown")]]:
            with self.assertRaises(ValueError):
                checks.check_links(rows, omitted, parent)

    def test_shared_import(self):
        key = ("LeanGeometry.Common", "KAWA.bound")
        edge = ("KAWA.bound", "KAWA.input")
        shared = {key[0]}
        rows, links = {key: ["propext"]}, [edge]
        for audit, edges in [({}, []), ({key: []}, [edge]), (dict(rows), []),
                             (dict(rows), [edge, (key[1], "KAWA.other")])]:
            with self.subTest(audit=audit, edges=edges), self.assertRaises(ValueError):
                checks.merge_reports(rows, links, audit, edges, shared)
        extra = ("LeanGeometry.Extension", "KAWA.result")
        use = (extra[1], key[1])
        checks.merge_reports(rows, links, {**rows, extra: []}, [edge, use], shared)
        self.assertEqual(rows, {key: ["propext"], extra: []})
        self.assertEqual(links, [edge, use])

    def test_import_closure(self):
        a, b = checks.ENTRY.values()
        graph = {a: {"Mathlib.X"}, b: {a, "LeanGeometry.C"}, "LeanGeometry.C": set()}
        self.assertEqual(checks.scopes(graph), {"Lecture": {a}, "Integration": {b, "LeanGeometry.C"}})
        with self.assertRaises(ValueError):
            checks.scopes({a: set(), b: set()})
        with self.assertRaises(ValueError):
            checks.scopes({a: set(), b: {a, "LeanGeometry.Missing"}})
