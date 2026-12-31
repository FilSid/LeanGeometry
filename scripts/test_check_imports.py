"""Candidate discovery and isolated probes. No Lean installation needed."""

import io
import json
from pathlib import Path
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

if __package__:
    from . import check_imports as ci, check_knowledge_map as km, check_external as external
else:
    import check_imports as ci, check_knowledge_map as km, check_external as external

LIBRARY = "LeanGeometry"
BASE, TOPIC = "LeanGeometry.Base", "LeanGeometry.Topic"
DIRECT, VIA = "LeanGeometryTests.Direct", "LeanGeometryTests.Via"
CLIENT = "test/independent/Example.lean"


class ClientTests(unittest.TestCase):
    def test_elliptic_proof_imports_follow_the_actual_endpoints(self):
        support, other = "LeanGeometry.Support", "LeanGeometry.Unrelated"
        graph = {TOPIC: {BASE}, BASE: {support}, support: {"Mathlib.Init"}, other: set()}
        record = {"endpoints": [{"module": TOPIC}, {"module": BASE}],
                  "integration": {"providers": [TOPIC, BASE, support]}}
        ci.check_elliptic_providers(graph, record)
        for deps in (set(), {support, other}):
            with self.subTest(deps=deps), self.assertRaisesRegex(SystemExit, "Elliptic proof"):
                ci.check_elliptic_providers({**graph, BASE: deps}, record)

    def test_extracted_topics_are_independent_but_legacy_imports_still_work(self):
        smooth = "LeanGeometry.MeanCurvatureFlow"
        old = "LeanGeometry.Ilmanen1995.VectorFirstVariation"
        compat = "LeanGeometry.TestOptIn"
        graph = {ci.LIB: {smooth, old}, old: {BASE}, smooth: {BASE},
                 BASE: {"Mathlib.Analysis"}, compat: {"PaperLib.Flow"}}
        ci.check_topic_boundaries(graph)
        with self.assertRaisesRegex(SystemExit, "paper module"):
            ci.check_topic_boundaries({**graph, BASE: {"LeanGeometry.Ilmanen1995.Other"}})
        with self.assertRaisesRegex(SystemExit, "opt-in"):
            ci.check_topic_boundaries({**graph, old: {compat}})

    def test_legacy_imports_serve_clients_only(self):
        old = "LeanGeometry.Compat.PDE.Euclidean"
        new = "LeanGeometry.Bridges.PDE.Euclidean"
        graph = {old: {new}, new: {BASE}, DIRECT: {old}, BASE: set()}
        ci.check_topic_boundaries(graph)
        for caller in (LIBRARY, TOPIC, new, old):
            with self.subTest(caller=caller), self.assertRaisesRegex(SystemExit, "legacy import"):
                ci.check_topic_boundaries({**graph, caller: {old}})

    def test_paperlib_split_keeps_each_direct_client_and_test_import(self):
        graph = {
            LIBRARY: set(), TOPIC: {"PaperLib.Plane"}, DIRECT: {"PaperLib.Flow"},
            CLIENT: {"PaperLib.Area"}, "PaperLib.Plane": {"PaperLib.Base"},
            "PaperLib.Base": set(), "PaperLib.Flow": set(), "PaperLib.Area": set(),
        }
        clients = {LIBRARY, TOPIC, DIRECT, CLIENT}
        record = {"entries": ["PaperLib.Plane", "PaperLib.Flow", "PaperLib.Area"],
                  "library": ["PaperLib.Plane", "PaperLib.Base"],
                  "maintained": sorted(graph.keys() - clients)}
        external.check_paperlib(record, graph, clients)
        for bad in ({TOPIC: set()}, {CLIENT: set()}, {LIBRARY: {"PaperLib.Plane"}},
                    {"PaperLib.Plane": {"PaperLib.Area"}}, {DIRECT: set()}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                external.check_paperlib(record, graph | bad, clients)

    def test_lean_batch_checks_every_header(self):
        with self.assertRaisesRegex(SystemExit, "one line"):
            ci.imports({BASE: Path("A\nB.lean")})
        files = {BASE: Path("A.lean"), TOPIC: Path("B.lean")}
        entry = {"errors": [], "result": {"imports": [{"module": BASE}]}}
        with patch("subprocess.check_output") as lean:
            lean.return_value = json.dumps({"imports": [entry, {"errors": ["bad import"]}]})
            with self.assertRaisesRegex(SystemExit, "B.lean: bad import"):
                ci.imports(files)
            self.assertEqual(ci.imports(files, roots={BASE})[BASE], {BASE})
            with self.assertRaisesRegex(SystemExit, "B.lean: bad import"):
                ci.imports(files, roots={TOPIC})
            lean.return_value = json.dumps({"imports": [{"errors": ["bad import"]}, entry]})
            with self.assertRaisesRegex(SystemExit, "A.lean: bad import"):
                ci.imports(files, roots={TOPIC})
            with self.assertRaisesRegex(SystemExit, "bad import"):
                ci.imports({ci.TEST: Path("All.lean"), TOPIC: Path("B.lean")}, roots={TOPIC})
            lean.return_value = json.dumps({"imports": [entry]})
            with self.assertRaises(ValueError):
                ci.imports(files)

    def test_default_check_still_requires_registration(self):
        graph = {BASE: set(), DIRECT: {BASE}, ci.TEST: set()}
        with (
            patch("sys.argv", ["check"]),
            patch.object(ci, "independent_roots", return_value=set()),
            patch.object(ci, "sources", side_effect=[{BASE: None}, {DIRECT: None, ci.TEST: None}]),
            patch.object(ci, "imports", return_value=graph),
            patch.object(km, "indexed_imports") as index,
        ):
            with self.assertRaisesRegex(SystemExit, "Unregistered test modules"):
                ci.main()
            index.assert_not_called()

    def test_shared_clients_and_indirect_import(self):
        graph = {BASE: set(), TOPIC: {BASE}, DIRECT: {BASE}, VIA: {TOPIC},
                 ci.TEST: {DIRECT, VIA}, CLIENT: {TOPIC}}
        with (
            patch.object(km, "indexed_imports", return_value={TOPIC: ["result"]}),
            redirect_stdout(io.StringIO()) as output,
        ):
            ci.show_clients(graph, {BASE, TOPIC}, {ci.TEST, DIRECT, VIA}, {CLIENT}, [BASE, DIRECT])
        text = output.getvalue()
        self.assertEqual(text.count("+" + DIRECT), 1)
        self.assertIn("Other reachable tests: +" + VIA, text)
        self.assertNotIn("+" + ci.TEST, text.split())
        self.assertIn(CLIENT, text)
        self.assertIn("Indexed imports: " + TOPIC, text)

    def test_empty_scope_is_explicit(self):
        with redirect_stdout(io.StringIO()) as out, patch.object(km, "indexed_imports", return_value={}):
            ci.show_clients({BASE: set()}, {BASE}, set(), set(), [BASE])
        self.assertIn("No static client", out.getvalue())

    def test_unknown_import_aborts_before_any_probe(self):
        with (
            patch.object(km, "indexed_imports", return_value={BASE: ["result"]}),
            patch("sys.argv", ["check", BASE, TOPIC]),
            patch("subprocess.run") as run,
            redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as exc,
        ):
            km.main()
        self.assertNotEqual(exc.exception.code, 0)
        run.assert_not_called()

    def test_one_isolated_probe_per_selected_import(self):
        groups = {BASE: ["a", "_root_.KAWA.b"], TOPIC: ["c"], "LeanGeometry.Other": ["d"]}
        with (
            patch.object(km, "indexed_imports", return_value=groups),
            patch("sys.argv", ["check", TOPIC, BASE, TOPIC]),
            patch("subprocess.run") as run,
            redirect_stdout(io.StringIO()),
        ):
            run.return_value.returncode = 0
            km.main()
        sources = [call.kwargs["input"] for call in run.call_args_list]
        self.assertEqual(len(sources), 2)
        self.assertTrue(all(s.count("import ") == 1 for s in sources))
        self.assertIn("import " + BASE, sources[0])
        self.assertEqual(sources[0].count("#print sig"), 2)
        self.assertIn("#print sig LeanGeometry.a\n", sources[0])
        self.assertIn("#print sig _root_.KAWA.b\n", sources[0])
        self.assertIn("import " + TOPIC, sources[1])
