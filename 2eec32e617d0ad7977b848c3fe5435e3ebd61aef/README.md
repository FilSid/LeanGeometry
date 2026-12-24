# English documentation, mathematical navigation and rendering

Source [2eec32e617d0ad7977b848c3fe5435e3ebd61aef](https://github.com/FilSid/LeanGeometry/tree/2eec32e617d0ad7977b848c3fe5435e3ebd61aef), compared with [8eb0d15](https://github.com/FilSid/LeanGeometry/tree/8eb0d155dc708fb48904d155ed40ebc2534762be).
These are editorial and regression checks during P6.5. They do not certify
a merge, establish authors' approval, measure search rank or document
independent-machine recovery.

## Reading and mathematical scope

- [First visit during editing](visitor.md) and [public revision walkthrough](public-reader.md)
- [GMT, curvature flow and Q-valued review](gmt-review.md)
- [KAWA and QinBridge review](kawa-review.md)

The source comparisons led to clarifications in `94d60a7` and `dd2b601`.
In particular, no creation uses a nondegenerate interval inside the time
domain, and the signed velocity condition depends on the rescaling parameter.
The KAWA notes specify exactness, positive matrix size and the exponents
covered by the Lean proof. A reader using only public files at `2208c98` found
all six targets. The final edit distinguishes the closed embedded case
in GMT-stack 14.6.2 and the missing Hausdorff measure comparison from
the weight identity already proved. No mathematical source file changed. These are
selected comparisons against declarations and uses. They cannot establish
the fidelity of every sentence to every edition.

## Source and derived documents

- A scan of UTF-8 text in tracked files for U+3400–9FFF and U+F900–FAFF
  found 114,194 characters in 29 paths at the base, including generated
  views. The new tree has none in 2,320 paths. The recorded command list
  in `docs/upstreams.json` retains its original full-width separators.
  Recursive comparison found identical keys, types and list lengths,
  with differences confined to 244 strings originally containing Chinese.
  The toolchain, Lake configuration and locks, license files, third-party
  notices, mailmap and the README credit and license section are unchanged.
  Historical evidence files retain their original language.
- [KAWA data and generation](kawa.txt). In `papers/Tosatti-KAWA` run
  `python3 scripts/catalog.py` and `python3 scripts/explorer.py`, then
  `node scripts/check_explorer.cjs`. Both tracked outputs regenerated
  byte for byte. The baseline comparison included numeric and mathematical
  symbols, references, dependency and status data. [Chromium checks](ui2.log)
  at 1180 and 390 pixels covered searches, selection, an empty result and
  prerequisites. The phone layout was retested after aligning the arrows.
- A local GitHub-flavored Markdown parse resolved 2,319 relative references
  including 1,126 fragments or line ranges. It checked inbound links as
  well. It did not test availability of every external citation. KaTeX and
  [MathJax](math.log) parsed all 664 expressions. In a [local Chromium](layout.log)
  layout check of 35 pages with a top-level heading, wide tables, code and
  display equations could scroll within the page at 390 and 1180 pixels.
- Actual GitHub HTML revealed emphasis and escaping conflicts missed in
  local previews at `1d2b887`. Inspect the `article` in the GitHub blob page
  at the final source hash for each [listed file](github.log). The ordered
  text of its `math-renderer` elements agreed with the parsed source
  expressions after decoding angle brackets and ignoring delimiters and
  whitespace. [Section targets](anchors.log) resolved against rendered IDs,
  including the revised Kähler cone link. This checks the markup served
  by GitHub, not client-side typesetting on every device.

## Executable checks

- [Main library and audits](full.log). Dependency lock, imports, skills,
  `lake build --wfail LeanGeometry LeanGeometryTests` and independent
  Lean processes for the library, Starter, PaperLib, DLS and special audits.
  All 16 Knowledge Map imports passed. [Workflow tests](unit.log) used
  `python3 -m unittest discover -s scripts`.
- [Paper checks](paper.log). A separate local working copy used the
  KAWA library and tests with `--wfail` and checked current QinBridge
  targets with `--wfail --no-build`. Both ran the respective `check.py`
  suites. The generated axiom and edge tables matched all four tracked
  files byte for byte.
- [Examples](examples.log). The six fenced Lean blocks in the README,
  Knowledge Map, PaperLib guide and research planning page ran separately
  with `-DautoImplicit=false -DwarningAsError=true`. The first README
  block and Starter ran with `-f examples/starter/mathlib.toml`.
- [Pinned replay](replay.log). A new remote clone checked out the tangent
  transfer certificate's source `0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2`.
  The toolchain and manifest matched. After checking the sparse PaperLib
  checkout, Lake built `+LeanGeometryTests.TangentTransfer` with `--wfail`
  and a separate `lake env lean -DwarningAsError=true` checked the client.

The checks used prepared dependencies on the same machine. Some ran before
the final prose and TeX fixes. The build inputs, topic imports and Lean
examples remained unchanged. The public HTML comparison used the final hash.
