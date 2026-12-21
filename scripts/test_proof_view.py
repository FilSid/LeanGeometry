"""Offline checks for the optional reader. Run python3 scripts/test_proof_view.py."""

import copy
import hashlib
import json
import sys
import unittest
from unittest.mock import patch

import proof_view as view
import acceptance


class ReaderTests(unittest.TestCase):
    def setUp(self):
        self.case = json.loads((view.ROOT / "examples/proof-view/plane.json").read_text())
        self.case["steps"][0]["nodes"] = ["base"]
        self.graph = dict(
            nodes=[dict(id=k, deps=["base"] if k == "root" else [],
                        routes=["A", "B"] if k == "root" else [], topology_status="REVIEWED")
                   for k in ["root", "base", "A", "B"]],
            source_gaps=["B"], topology_review_queue=[], outside_root_closure=[],
            uncovered_nodes=[])

    def linked(self):
        raw = json.dumps(self.graph).encode()
        self.case["graph_sha256"] = hashlib.sha256(raw).hexdigest()
        return view.source_nodes(self.case, raw)

    def test_joint_and_alternative_dependencies(self):
        rows = self.linked()
        self.assertEqual(rows[0]["deps"], ["base"])
        self.assertEqual(rows[0]["routes"], ["A", "B"])
        self.assertTrue(rows[-1]["gap"])
        self.assertFalse(rows[2]["gap"])

    def test_real_exporter_with_fixture_coverage(self):
        directory = view.ROOT / ".agents/skills/build-proof-dependency-graph/scripts"
        with patch.object(sys, "path", [str(directory), *sys.path]):
            import test_proof_depgraph as fixture
        node = fixture.node
        text = "\n\n".join((
            fixture.header(), node("base"), node("other"),
            node("root#one", kind="route", deps="base", route_for="root"),
            node("root#two", kind="route", deps="other", route_for="root"),
            node("root", kind="proposition", deps="base", routes="root#one, root#two")))
        keys = ["root", "base", "other", "root#one", "root#two"]
        coverage = fixture.manifest(*(fixture.manifest_item("m." + k, "NODE " + k) for k in keys))
        analysis = fixture.GraphTests().analyse(text, coverage, require_reviewed=True,
                                                require_complete_coverage=True,
                                                require_all_reachable=True)
        self.assertFalse(analysis.diagnostics)
        raw = fixture.graph.as_json(analysis).encode()
        self.case["graph_sha256"] = hashlib.sha256(raw).hexdigest()
        rows = view.source_nodes(self.case, raw)
        root = next(n for n in rows if n["id"] == "root")
        self.assertEqual(root["deps"], ["base"])
        self.assertEqual(root["routes"], ["root#one", "root#two"])

    def test_certificate_is_scoped_to_selected_clients(self):
        # Synthetic output exercises the real printer, never an actual verdict.
        rev = "a" * 40
        name = self.case["steps"][0]["lean"][0]
        review = dict.fromkeys(acceptance.FIELDS, "fixture")
        review.update(revision=rev, module=self.case["module"], declarations=[name])
        with patch.object(acceptance, "run", return_value="fixture"), \
                patch.object(acceptance, "validate"), patch.object(acceptance, "check_revision"):
            report = acceptance.certificate(review)
        self.assertEqual(view.attached_names(report, rev, False, self.case), [name])
        for invalid, dirty in [(report, True), (report.replace(rev, "b"*40), False),
                               (report.replace(name, self.case["compare"][0]), False),
                               (report.replace(self.case["module"], "Other.Import"), False),
                               ("NOT READY", False)]:
            with self.assertRaises(ValueError):
                view.attached_names(invalid, rev, dirty, self.case)

    def test_version_mismatch_or_omission(self):
        self.linked()
        for raw in [None, json.dumps(self.graph).encode() + b" "]:
            with self.assertRaises(ValueError):
                view.source_nodes(self.case, raw)

    def test_incomplete_topology(self):
        original = self.graph
        for key in ("topology_review_queue", "uncovered_nodes", "outside_root_closure"):
            self.graph = dict(original, **{key: ["root"]})
            with self.assertRaises(ValueError):
                self.linked()
        for key, value in (("deps", ["missing"]), ("routes", ["unknown"]),
                           ("id", "A"), ("topology_status", "OPEN")):
            self.graph = copy.deepcopy(original)
            self.graph["nodes"][0][key] = value
            with self.assertRaises(ValueError):
                self.linked()
        self.graph = original
        self.case["steps"][0]["nodes"] = ["unknown"]
        with self.assertRaises(ValueError):
            self.linked()

    def test_names_and_paths(self):
        for key, value in [("module", "Mathlib"), ("source", "javascript:alert(0)"),
                           ("test", "test/../AGENTS.md"), ("compare", ["A.B\n#eval 1"])]:
            with self.assertRaises(ValueError):
                view.validate(dict(self.case, **{key: value}))

    def test_one_theorem_can_support_multiple_steps(self):
        steps = self.case["steps"]
        steps.append(steps[0])
        self.assertEqual(len(view.validate(self.case)), 4)

    def test_wrong_name_or_missing_evidence(self):
        for output in ["", '{"name":"Other.name"}']:
            with patch.object(view, "run", side_effect=[view.MARK + "theorem X.name", output]):
                with self.assertRaises(ValueError):
                    view.inspect("X.Module", ["X.name"])

    def test_no_interpretation_of_embedded_markup(self):
        del self.case["steps"][0]["nodes"]
        self.case["claim"] = "</script><script>bad()</script>"
        with patch.object(view, "run"), patch.object(view, "inspect", return_value={}), \
                patch.object(view, "snapshot", return_value=("a" * 40, True)):
            self.assertNotIn(self.case["claim"], view.render(self.case))


if __name__ == "__main__":
    unittest.main()
