"""Check both generated views of the Tosatti lecture ledger without running Lean."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from .kawa import catalog
else:
    from kawa import catalog


class CatalogTests(unittest.TestCase):
    def test_current_views(self):
        rendered = catalog.render(catalog.ROOT / "docs/kawa-audits/axioms.tsv")
        self.assertEqual(set(rendered), {"Checklist.md", "Dependencies.html"})
        for name, text in rendered.items():
            with self.subTest(file=name):
                self.assertEqual((catalog.DOCS / name).read_bytes(), text.encode("utf8"))

    def test_source_link_checks(self):
        row = next(r for r in catalog.records(catalog.DOCS / "progress.tsv") if r["declarations"] != "—")
        name, link = row["declarations"].split()[0], row["sourceLinks"].split()[0]
        item = dict(ID=row["ID"], declarations=name, sourceLinks=link)
        module = link.split(".lean#L")[0].removeprefix("../../../").replace("/", ".")
        public = {(module, name)}
        with self.assertRaisesRegex(ValueError, "Missing public provider"):
            catalog.source_links(item, {(module + ".Wrong", name)})
        with self.assertRaisesRegex(ValueError, "Broken declaration link"):
            catalog.source_links(dict(item, sourceLinks=link.split("#")[0] + "#L1"), public)
        with self.assertRaisesRegex(ValueError, "Missing source location"):
            catalog.source_links(dict(item, declarations=name + " " + name), public)

    def test_refresh_uses_full_lean_declaration_location(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(catalog, "ROOT", Path(directory)):
            path = Path("LeanGeometry/Test.lean")
            (catalog.ROOT / path.parent).mkdir()
            (catalog.ROOT / path).write_text(
                "namespace A\ndef f := 0\nend A\nnamespace B\ndef f := 1\nend B\n")
            index = catalog.ROOT / ".lake/build/lib/lean" / path.with_suffix(".ilean")
            index.parent.mkdir(parents=True)
            link = "../../../LeanGeometry/Test.lean#L1"
            row = dict(ID="sample", declarations="B.f", sourceLinks=link)
            public = {("LeanGeometry.Test", "B.f")}
            data = dict(module="LeanGeometry.Test", decls={"A.f": [1, 0, 1, 10, 1, 4, 1, 5]})
            index.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "rebuild"):
                catalog.source_links(row, public, refresh=True)
            data["decls"]["B.f"] = [4, 0, 4, 10, 4, 4, 4, 5]
            index.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "Broken declaration link"):
                catalog.source_links(row, public)
            self.assertEqual(catalog.source_links(row, public, refresh=True),
                             [dict(decl="B.f", href=link[:-1] + "5")])
            row["sourceLinks"] = link[:-1] + "2"  # A.f occupies the old line of B.f.
            with self.assertRaisesRegex(ValueError, "Broken declaration link"):
                catalog.source_links(row, public)
            self.assertEqual(catalog.source_links(row, public, refresh=True),
                             [dict(decl="B.f", href=link[:-1] + "5")])
            data["module"] = "LeanGeometry.Other"
            index.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "rebuild"):
                catalog.source_links(row, public, refresh=True)

    def test_malformed_table(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "table.tsv"
            for row in ("KAWA.f", "KAWA.f\tpublic\tunexpected"):
                with self.subTest(row=row), self.assertRaisesRegex(ValueError, "Malformed"):
                    path.write_text("declaration\tvisibility\n" + row + "\n", encoding="utf8")
                    catalog.records(path)


if __name__ == "__main__":
    unittest.main()
