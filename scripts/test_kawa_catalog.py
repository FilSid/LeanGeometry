"""Check both generated views of the Tosatti lecture ledger without running Lean."""

from pathlib import Path
import tempfile
import unittest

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

    def test_malformed_table(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "table.tsv"
            for row in ("KAWA.f", "KAWA.f\tpublic\tunexpected"):
                with self.subTest(row=row), self.assertRaisesRegex(ValueError, "Malformed"):
                    path.write_text("declaration\tvisibility\n" + row + "\n", encoding="utf8")
                    catalog.records(path)


if __name__ == "__main__":
    unittest.main()
