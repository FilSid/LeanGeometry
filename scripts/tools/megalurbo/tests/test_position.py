"""Boundaries and native Beam responses, independent of the Lean installation."""
from pathlib import Path
from runpy import run_path
import unittest
from unittest.mock import Mock, call

query = run_path(Path(__file__).resolve().parents[1] / "src/position.py")["query"]
DONE = {"document_progress": {"done": True}}


class PositionTests(unittest.TestCase):
    def test_before_and_after_keep_hypotheses(self):
        goals = [dict(goal_prefix="⊢ ", user_name="left", target="p",
                      hyps=[dict(names=["h"], type="p")])]
        tool = Mock(side_effect=[dict(DONE, goals=goals), dict(DONE, goals=[])])
        result = query(tool, "goal", "X.lean", "by\r\n🎯λ exact h".encode(), 3, 2, 4)
        self.assertEqual(result, dict(before=goals, after=[]))
        self.assertEqual(tool.call_args_list, [
            call("lean_goals", path="X.lean", version=3, line=1, character=4, mode=mode)
            for mode in ("before", "after")])

    def test_hover_range_and_empty_last_line(self):
        hover = dict(contents=dict(kind="markdown", value="n : Nat"),
                     range=dict(start=dict(line=0, character=0), end=dict(line=0, character=1)))
        tool = Mock(side_effect=[dict(DONE, **hover), dict(DONE, value=None)])
        self.assertEqual(query(tool, "hover", "X.lean", b"n\n", 1, 1, 1), hover)
        self.assertEqual(query(tool, "hover", "X.lean", b"n\n", 1, 2, 1), {"contents": None})
        tool.assert_called_with("lean_hover", path="X.lean", version=1, line=1, character=0)

    def test_invalid_input_never_queries(self):
        tool = Mock()
        for args in [(1, 0, 1), (1, 1, 0), (1, 1, 3), (1, 3, 1), (0, 1, 1), (True, 1, 1)]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                query(tool, "goal", "X.lean", b"n\r\n", *args)
        tool.assert_not_called()

    def test_reject_stale_or_incomplete_second_state(self):
        valid = dict(DONE, goals=[])
        for bad in [dict(valid, version=1), dict(valid, path="Y.lean"),
                    dict(valid, document_progress={"done": False}),
                    dict(valid, code="contentModified"), dict(DONE), dict(valid, goals=[{}])]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                query(Mock(side_effect=[valid, bad]), "goal", "X.lean", b"rfl", 2, 1, 1)


if __name__ == "__main__":
    unittest.main()
