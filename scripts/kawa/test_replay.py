"""Offline replay controls for the CI policy job, before any Lean installation."""

from contextlib import nullcontext, redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from . import replay, review


A, B = "DifferentialGeometry.A", "DifferentialGeometry.B"
OLD, NEW = "a" * 40, "b" * 40


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(redirect_stdout(io.StringIO()))
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.rows = [replay.Module(m, 2, 1, 1, 0, self.tmp / "dummy", {}) for m in (A, B)]

    def test_private_header_and_adapted_blob(self):
        row = self.rows[0]
        path = self.tmp / row.path
        path.parent.mkdir()
        path.write_bytes(b"module\n")
        local = hashlib.sha1(b"blob 7\0module\n").hexdigest()
        info = {"revision": replay.PIN, "maintained": [A]}
        index = {"vendored": {"differential-geometry": info}}
        source_map = {"revision": replay.PIN, "files": {str(row.path): [OLD, local]}}
        tree = {str(row.path): OLD}
        parsed = {"imports": [{"errors": [], "result": {}}]}
        self.enterContext(patch.object(replay, "original_blobs", return_value=tree))
        self.enterContext(patch.object(replay, "read_json",
                                       side_effect=lambda p: index if p.name == "upstreams.json" else source_map))
        self.enterContext(patch.object(replay, "run", side_effect=lambda *a, **kw: json.dumps(parsed)))

        def check(git=True, adapted=True):
            replay.check_sources("lean", self.tmp, git, adapted, [row], False)

        check()
        check(git=False)
        with self.assertRaisesRegex(ValueError, "Git mismatch"):
            check(adapted=False)
        tree[str(row.path)] = local
        check(adapted=False)
        with self.assertRaisesRegex(ValueError, "Git mismatch"):
            check()
        parsed["imports"][0]["result"] = {"imports": [{"module": B, "isExported": False}]}
        with self.assertRaisesRegex(ValueError, "headers differ"):
            check(git=False)
        path.write_bytes(b"module\n\n")
        with self.assertRaisesRegex(ValueError, "adapted Qin source"):
            check(git=False)

    def test_dynamic_inventory_requires_matching_provider(self):
        row = self.rows[0]
        row.obj.touch()
        output = (f'MODULE 1 {A} 2 2 0 0 ["{row.obj}", {{}}]\n'
                  'Unique safe names 1. Identical duplicate theorem records 1.\n'
                  'Checked 2 roots, 5 transitive constants, axioms []\n')
        call = self.enterContext(patch.object(replay, "run", return_value=output))
        args = ([], ["Other.Entry"], False, True)
        self.assertEqual(replay.inventory(*args, None, True)[0].name, A)
        with self.assertRaisesRegex(ValueError, "Wrong provider"):
            replay.inventory(*args, self.tmp, True)
        call.return_value = output.replace("names 1", "names 2")
        with self.assertRaisesRegex(ValueError, "Incomplete declaration"):
            replay.inventory(*args, None, True)

    def test_timeout_is_the_only_fallback_and_resumes(self):
        def process(stdout, status):
            return nullcontext(SimpleNamespace(stdout=io.StringIO(stdout), wait=lambda: status))

        why = "uncaught exception: while replaying declaration 'private.a':\n(kernel) deterministic timeout"
        failure = f"CHECK 1 {A}\n{why}\n"
        ok = f"CHECK 2 {B}\nOK 2 {B}\n"
        compare = self.enterContext(patch.object(replay, "source_check"))
        proc = self.enterContext(patch.object(replay.sp, "Popen"))

        def run(qin=self.tmp):
            replay.replay("lean", [], qin, self.tmp, self.rows, 1, 2, True)

        proc.side_effect = [process(failure, 1), process(ok, 0)]
        run()
        compare.assert_called_once_with("lean", [], self.tmp, self.tmp, self.rows[0])
        self.assertEqual(proc.call_args.args[0], ["replay", "external", "2", B])
        compare.reset_mock()
        for text, status, qin in [(failure, 1, None), (failure, -11, self.tmp),
                                  (failure + "another error\n", 1, self.tmp),
                                  (why, 1, self.tmp), (ok, 0, self.tmp),
                                  (f"CHECK 1 {A}\nCHECK 1 {A}\n", 1, self.tmp),
                                  (f"OK 1 {A}\n", 0, self.tmp),
                                  (f"CHECK 1 {A}\nOK 1 {A}\n", 0, self.tmp)]:
            proc.side_effect = [process(text, status)]
            with self.subTest(text=text, status=status, qin=qin), self.assertRaises(ValueError):
                run(qin)
        compare.assert_not_called()


class LogTests(unittest.TestCase):
    def setUp(self):
        source_map = {"revision": replay.PIN, "files": {
            "DifferentialGeometry/A.lean": [OLD, OLD], "DifferentialGeometry/B.lean": [OLD, NEW]}}
        self.enterContext(patch.object(review, "read_json", return_value=source_map))
        version = f"Lean (version 4.36.0, test, commit {replay.LEAN_REVISION}, Release)\n"
        inventory = ("Unique safe names 3. Identical duplicate theorem records 0.\n"
                     "Checked 3 roots, 6 transitive constants, axioms [Quot.sound, Classical.choice, propext]\n"
                     "Inventory: 2 modules, 4 entries, 3 safe, 2 theorems, 1 unsafe, 0 partial.\n")
        excluded = f"Excluded unsafe {A} / f\n"
        small = "1 modules, 1 entries, 1 safe, 1 theorems, 0 unsafe, 0 partial.\n"
        large = "1 modules, 3 entries, 2 safe, 1 theorems, 1 unsafe, 0 partial.\n"
        old = (inventory + f"Matched 2 source files against {replay.PIN}.\n"
               "Rechecking module 1 from source after uncaught exception: while replaying declaration 'a':\n"
               f"(kernel) deterministic timeout\nMATCH {A} 3\nOK 2 {B}\n"
               f"Kernel replay: {small}Source compile and ConstantInfo comparison: {large}"
               "Verified inclusive range 1..2.\n")
        self.quiet = version + old
        self.original = version + excluded + f"MODULE 1 {A} 2 1 1 0\nMODULE 2 {B} 1 1 0 0\n" + old
        self.adapted = (f"Replay mode adapted, roots ['Client']\n{version}MODULE 1 {B} 1 1 0 0\n"
                        f"{excluded}MODULE 2 {A} 2 1 1 0\n{inventory}"
                        f"SOURCE {B} {OLD} {NEW}\nSOURCE {A} {OLD} {OLD}\n"
                        f"Matched 2 sources and compiled headers, 1 adaptations, recorded upstream IDs {replay.PIN}.\n"
                        f"TIMEOUT 1 {B} b\nMATCH {B} 1\nOK 2 {A}\n"
                        f"Direct kernel replay: {large}Independent recompilation and ConstantInfo comparison: {small}"
                        "Verified inclusive range 1..2 of 2.\nReview each of the 1 TIMEOUT and MATCH pairs separately.\n")

    def test_different_indices_and_different_timeouts(self):
        expected = [("original", 1, A, "a", 3), ("adapted", 1, B, "b", 1)]
        self.assertEqual(review.review(self.adapted, self.original), expected)
        self.assertEqual(review.review(self.adapted, self.quiet, self.original), expected)
        with self.assertRaisesRegex(ValueError, "Missing verbose"):
            review.review(self.adapted, self.quiet)

    def test_malformed_records(self):
        for old, new in [("TIMEOUT 1", "TIMEOUT 2"), (f"MATCH {B} 1", f"MATCH {B} 2"),
                         (f"MATCH {B}", f"MATCH {A}"), ("OK 2", "OK 1"), ("1..2", "1..1"),
                         ("1 unsafe", "0 unsafe"), ("Excluded unsafe", "Excluded partial"),
                         ("Direct kernel replay", "Source"), (NEW, OLD), ("propext", "sorryAx")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                review.review(self.adapted.replace(old, new), self.original)
        with self.assertRaisesRegex(ValueError, "Non-timeout"):
            review.review(self.adapted, self.original.replace("deterministic timeout", "type mismatch"))
