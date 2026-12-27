"""Small checks for the active inventory, independent of any build or Git history."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import p8_inventory as inv
else:
    import p8_inventory as inv


class InventoryTest(unittest.TestCase):
    def test_clients_have_distinct_homes(self):
        paths = [(owner, f"{owner}/{folder}/negative-exports.txt")
                 for owner in (inv.KAWA, inv.BRIDGE) for folder in ("checks", "review")]
        inv.retirement.modules([inv.test_name(*p) for p in paths], "LeanGeometryTests")

    @patch.object(inv, "DRIVERS", {})
    def test_repeated_names_and_incomplete_dump(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory, "uses")
            rows = [["A", [["f", False, ["x"]]]], ["B", [["f", False, ["y"]]]]]
            path.write_text("".join(json.dumps(row) + "\n" for row in rows))

            def modules():
                return {m: dict(owner=inv.KAWA, declarations={"f": dict(visibility="public")})
                        for m in ("A", "B")}

            data = modules()
            inv.compiled([path], data, {})
            self.assertEqual(inv.coverage(data, inv.KAWA)["public"], 2)
            self.assertEqual(data["B"]["declarations"]["f"]["uses"], ["y"])
            with self.assertRaisesRegex(ValueError, "Duplicate module"):
                inv.compiled([path, path], modules(), {})
            path.write_text(json.dumps(rows[0]))
            with self.assertRaisesRegex(ValueError, "Missing compiled"):
                inv.compiled([path], modules(), {})
            path.write_text(json.dumps(["A", []]))
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                inv.compiled([path], modules(), {})

    def test_child_audit_excludes_parent_private_helpers(self):
        tree = Mock()
        tree.text.return_value = "declaration\tuses\nKAWA.g\tKAWA.x\n"
        modules = {
            "A": dict(owner=inv.KAWA, declarations={"_private.A.h": {}, "KAWA.x": {}}),
            "B": dict(owner=inv.BRIDGE, declarations={"KAWA.g": dict(
                uses=["_private.A.h", "KAWA.x", "Other.y"])}),
        }
        record = {"audit": ["axioms.tsv", "edges.tsv"]}
        inv.check_edges(tree, inv.BRIDGE, record, modules)
        self.assertEqual(record["extra_parent_edges"], [("B::KAWA.g", "_private.A.h")])
        tree.text.return_value = "declaration\tuses\n"
        with self.assertRaisesRegex(ValueError, "differing audit edges"):
            inv.check_edges(tree, inv.BRIDGE, record, modules)

    def test_mentions_are_separate_from_assertions(self):
        path = inv.KAWA + "/checks/a.txt"
        declarations = {n: dict(visibility="public") for n in ("KAWA.x", "KAWA.y")}
        inv.capture_tests({"A": dict(declarations=declarations)}, [path], {path: {"A"}},
                          {path: "example : True := x\nassert_no_sorry y\n"})
        self.assertEqual(declarations["KAWA.x"]["mentions"], [path])
        self.assertNotIn("assertions", declarations["KAWA.x"])
        self.assertEqual(declarations["KAWA.y"]["assertions"], [path])

    def test_support_paths_skip_ambiguous_names(self):
        modules = {"A": {"declarations": {
            "x": dict(uses=["z", "y"], passages={"2.1": 10})}},
            "B": {"declarations": {"y": dict(uses=["x"]), "z": dict(uses=[])}},
            "C": {"declarations": {"z": dict(uses=[])}}}
        inv.context(modules)
        self.assertEqual(modules["B"]["supports"], ["A::x", "B::y"])
        self.assertNotIn("supports", modules["C"])


if __name__ == "__main__":
    unittest.main()
