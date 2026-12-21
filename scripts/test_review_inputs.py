"""Review hints use only the canonical data returned by LeanAFskills."""

import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import review_inputs as inputs
else:
    import review_inputs as inputs


MODULE = "LeanGeometry.GMT.Varifold.Basic"
NAME = "LeanGeometry.GMT.Varifold.weight_apply"
WEIGHT = "LeanGeometry.GMT.Varifold.weight"


class ReviewInputsTests(unittest.TestCase):
    def setUp(self):
        self.root = dict(kind="theorem", type="law", levels=[], refs=[WEIGHT], module=MODULE)
        self.weight = dict(project=True, kind="def", type="measure", value="projection",
                           module=MODULE, olean="/old/path.olean", levels=[], refs=["Prod.fst", "AUTO_PROOF"])
        self.external = dict(project=False, module="Init.Prelude", olean="/lean/Init/Prelude.olean")
        self.data = dict(complete=True, theorems={NAME: self.root},
                         consts={WEIGHT: self.weight, "Prod.fst": self.external})

    def rows(self):
        return inputs.statement_rows(self.data, [NAME])

    def test_changed_definition_under_identical_statement(self):
        old = self.rows()
        self.weight["olean"] = "/new/path.olean"
        self.assertEqual(old, self.rows())
        self.weight["value"] = "reflection"
        new = self.rows()
        self.assertEqual(old[0], new[0])
        self.assertNotEqual(old[1], new[1])
        self.assertIn(WEIGHT, new[1])
        self.assertEqual(old[2], new[2])

    def test_changed_external_owner_and_local_constructor(self):
        old = self.rows()
        self.external["module"] = "Other"
        self.assertNotEqual(old[-1], self.rows()[-1])
        self.data["consts"]["Box.mk"] = dict(self.weight, kind="ctor", type="a")
        old = self.rows()
        self.data["consts"]["Box.mk"]["type"] = "b"
        self.assertNotEqual(old, self.rows())

    def test_unavailable_inputs_do_not_look_unchanged(self):
        for obj, key, value in [(self.root, "kind", "def"), (self.weight, "project", False),
                                (self.weight, "missing", True), (self.data, "complete", False),
                                (self.data, "theorems", {}), (self.root, "type", ""),
                                (self.weight, "value", None), (self.weight, "refs", ["missing"]),
                                (self.data, "consts", {})]:
            with self.subTest(key=key), patch.dict(obj, {key: value}), self.assertRaises(ValueError):
                self.rows()

    def test_require_fresh_build_and_stable_checkout(self):
        side = Mock()
        side.stale.return_value = "stale"
        with patch.object(inputs.stmt_check, "prepare", return_value=(side, side)), \
                patch.object(inputs.acceptance, "run", return_value="commit"), \
                patch.object(inputs.acceptance, "check_revision") as check:
            with self.assertRaisesRegex(ValueError, "stale"):
                inputs.inspect(MODULE, [NAME])
            side.dump.assert_not_called()
            side.stale.return_value = None
            side.dump.return_value = ("", self.data)
            check.side_effect = [None, ValueError("changed")]
            with self.assertRaisesRegex(ValueError, "changed"):
                inputs.inspect(MODULE, [NAME])


if __name__ == "__main__":
    unittest.main()
