"""Candidate discovery and isolated probes. No Lean installation needed."""

import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

if __package__:
    from . import check_imports as ci, check_knowledge_map as km, prepare_paperlib_checkout as paperlib
else:
    import check_imports as ci, check_knowledge_map as km, prepare_paperlib_checkout as paperlib

BASE, TOPIC = "LeanGeometry.Base", "LeanGeometry.Topic"
DIRECT, VIA = "LeanGeometryTests.Direct", "LeanGeometryTests.Via"
CLIENT = "test/independent/Example.lean"


class ClientTests(unittest.TestCase):
    def test_extracted_topics_are_independent_but_legacy_imports_still_work(self):
        smooth = "LeanGeometry.MeanCurvatureFlow"
        old = "LeanGeometry.Ilmanen1995.VectorFirstVariation"
        compat = "LeanGeometry.Compat.Brakke.PaperLib"
        graph = {ci.LIB: {smooth, old}, old: {BASE}, smooth: {BASE},
                 BASE: {"Mathlib.Analysis"}, compat: {"PaperLib.Flow"}}
        ci.check_topic_boundaries(graph)
        with self.assertRaisesRegex(SystemExit, "paper module"):
            ci.check_topic_boundaries({**graph, BASE: {"LeanGeometry.Ilmanen1995.Other"}})
        with self.assertRaisesRegex(SystemExit, "opt-in"):
            ci.check_topic_boundaries({**graph, old: {compat}})

    def test_paperlib_checkout_covers_direct_clients_after_an_upstream_split(self):
        with TemporaryDirectory() as tmp, patch.object(paperlib, "ROOT", Path(tmp)):
            root = Path(tmp)
            smoke = root / "test/LeanGeometryTests/PaperLibSmoke.lean"
            for path, line in {
                smoke: "import PaperLib.Flow",
                root / "LeanGeometry/Compat/Plane.lean": "public import PaperLib.Plane",
                root / "test/independent/Check.lean": "import all PaperLib.Area",
                root / "examples/starter/.lake/packages/Test.lean": "import PaperLib.Unrelated",
            }.items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(line, encoding="utf-8")
            expected = ["/PaperLib/" + m + ".lean" for m in ("Area", "Base", "Flow", "Plane")]
            for flow in ("import PaperLib.Plane", ""):
                sources = {"pin:PaperLib/Flow.lean": flow, "pin:PaperLib/Plane.lean": "import PaperLib.Base",
                           "pin:PaperLib/Area.lean": "", "pin:PaperLib/Base.lean": ""}
                # Supply the parsed fixture edges without installing Lean in the plan job.
                def headers(files):
                    return {key: {word for word in path.read_text().split() if word.startswith("PaperLib.")}
                            for key, path in files.items()}

                with patch.object(paperlib, "imports", side_effect=headers), \
                     patch.object(paperlib, "git", side_effect=lambda repo, cmd, spec: sources[spec]) as git:
                    self.assertEqual(paperlib.closure(root, "pin", smoke), expected)
                    self.assertEqual(git.call_count, len(expected))

    def test_lean_batch_checks_every_header(self):
        with self.assertRaisesRegex(SystemExit, "one line"):
            ci.imports({BASE: Path("A\nB.lean")})
        files = {BASE: Path("A.lean"), TOPIC: Path("B.lean")}
        entry = {"errors": [], "result": {"imports": [{"module": BASE}]}}
        with patch("subprocess.check_output") as lean:
            lean.return_value = json.dumps({"imports": [entry, {"errors": ["bad import"]}]})
            with self.assertRaisesRegex(SystemExit, "B.lean: bad import"):
                ci.imports(files)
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
        groups = {BASE: ["a", "b"], TOPIC: ["c"], "LeanGeometry.Other": ["d"]}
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
        self.assertIn("import " + TOPIC, sources[1])
