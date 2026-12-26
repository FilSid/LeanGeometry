"""Offline checks for the optional reader. Run python3 scripts/test_proof_view.py."""

import copy
import hashlib
import json
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import acceptance, proof_view as view
else:
    import acceptance
    import proof_view as view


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

    def certificate(self):
        # Synthetic output exercises the real printer, never an actual verdict.
        rev = "a" * 40
        name = self.case["steps"][-1]["lean"][0]
        review = dict(revision=rev, module=self.case["module"], declarations=[name],
                      author="Writer", reviewer="Reader", verdict="pass", source="Fixture",
                      claim="A disappearing linear plane\nwith multiplicity one.",
                      comparison="Uses stationarity and drop.\n\nThe affine case remains open.")
        evidence = ["fixture"] * (len(acceptance.CHECKS) - 1) + [
            "Checked 4 declarations (0 private) in 2 modules. Axioms []",
            f"Provider {name} {review['module']}\ntheorem {name} : True\n'{name}' does not depend on any axioms"]
        with patch("sys.stderr"), patch.object(acceptance, "run", side_effect=evidence), \
                patch.object(acceptance, "check_revision"):
            report = acceptance.certificate(review, f"Build provenance: PASS {rev}\nFixture log".encode())
        return report, rev, name

    def test_certificate_is_scoped_to_selected_clients(self):
        report, rev, name = self.certificate()
        self.assertEqual(view.attached_review(report, rev, False, self.case)[0], {name: self.case["module"]})
        for invalid, dirty in [(report, True), (report.replace(rev, "b"*40), False),
                               (report.replace(name, self.case["compare"][0]), False),
                               (report.replace(self.case["module"], "LeanGeometry"), False),
                               (report.replace(self.case["module"], "Other.Import"), False),
                               ("NOT READY", False)]:
            with self.assertRaises(ValueError):
                view.attached_review(invalid, rev, dirty, self.case)

    def test_intake_can_read_a_new_module_before_checkout(self):
        report, rev, name = self.certificate()
        module = "LeanGeometry.NewModuleInPR"
        report = report.replace(self.case["module"], module)
        with patch.object(acceptance.Path, "is_file", side_effect=AssertionError):
            review = acceptance.parse_certificate(report, rev)
        self.assertEqual(review["revision"], rev)
        self.assertEqual(review["module"], module)
        self.assertEqual(review["declarations"], [name])
        self.assertEqual(review["claim"], "A disappearing linear plane\nwith multiplicity one.")
        self.assertTrue(review["summary"].startswith("Claim       " + review["claim"]))
        with self.assertRaisesRegex(ValueError, "no current library source"):
            acceptance.validate(review)
        with patch.object(acceptance, "run") as run:
            with self.assertRaisesRegex(ValueError, "no current library source"):
                acceptance.certificate(review, f"Build provenance: PASS {rev}\nFixture log".encode())
            run.assert_not_called()
        with self.assertRaisesRegex(ValueError, "no current library source"):
            view.attached_review(report, rev, False, dict(self.case, module=module))

    def test_independent_review_can_belong_to_another_package(self):
        report, rev, _ = self.certificate()
        parsed = acceptance.parse_certificate(report, rev)
        review = {key: parsed[key] for key in ("revision", *acceptance.REVIEW_FIELDS)}
        acceptance.validate_review(review)
        for bad in (dict(reviewer="writer"), dict(verdict="pending"), dict(source="<source>")):
            with self.assertRaises(ValueError):
                acceptance.validate_review(dict(review, **bad))

    def test_declarations_come_only_from_the_public_client(self):
        report, rev, name = self.certificate()
        report = report.replace("Source      Fixture",
                                "Source      Fixture\n    assert_no_sorry LeanGeometry.Prose")
        report = report.replace(f"theorem {name} :", f"assert_no_sorry LeanGeometry.Output\ntheorem {name} :")
        self.assertEqual(acceptance.parse_certificate(report, rev)["declarations"], [name])

    def test_incomplete_certificate(self):
        report, rev, name = self.certificate()
        for invalid in (report.replace("Verdict     pass", "Verdict     pending"),
                        report.replace("Reader", "Writer"),
                        report.replace("    Source      Fixture\n", ""),
                        report.replace(self.case["module"], "Other.Import"),
                        report.replace(name, "Other.name"),
                        report.replace("#print sig " + name, "#print sig Other.name"),
                        report.partition("```text")[0], report.partition("require separate")[0],
                        report + report):
            with self.assertRaises(ValueError):
                acceptance.parse_certificate(invalid, rev)

    def test_certificate_scope_is_separate_from_the_source_claim(self):
        report, rev, name = self.certificate()
        del self.case["steps"][0]["nodes"]

        def snapshot(certificate, provider=self.case["module"]):
            evidence = {name: {"module": provider}}
            with patch.object(view, "run"), patch.object(view, "inspect", return_value=evidence), \
                    patch.object(view, "repository", return_value=None), \
                    patch.object(view, "snapshot", return_value=(rev, False)):
                html = view.render(self.case, certificate=certificate)
            return json.loads(html.split('id="snapshot">', 1)[1].split("</script>", 1)[0])

        data = snapshot(report)
        with self.assertRaisesRegex(ValueError, "Compiled provider"):
            snapshot(report, "Mathlib.Init")
        self.assertEqual(data["case"]["claim"], self.case["claim"])
        self.assertEqual(data["certificate"], report)
        self.assertEqual(data["covered"], [name])
        self.assertIn("A disappearing linear plane\nwith multiplicity one.", data["review"])
        self.assertIn("Uses stationarity and drop.\n\nThe affine case remains open.", data["review"])
        self.assertIsNone(snapshot(None)["review"])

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
        for key, value in [("idea", {}), ("module", "Mathlib"), ("source", "javascript:alert(0)"),
                           ("test", "test/../AGENTS.md"), ("compare", ["A.B\n#eval 1"])]:
            with self.assertRaises(ValueError):
                view.validate(dict(self.case, **{key: value}))

    def test_one_theorem_can_support_multiple_steps(self):
        steps = self.case["steps"]
        steps.append(steps[0])
        self.assertEqual(len(view.validate(self.case)), 4)

    def test_root_theorem_through_its_advertised_import(self):
        self.case.update(module="LeanGeometry.Imports.Riemannian", compare=[])
        self.case["steps"] = [dict(self.case["steps"][0], lean=["norm_tangentSpace_vectorSpace"])]
        self.assertEqual(view.validate(self.case), ["norm_tangentSpace_vectorSpace"])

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
