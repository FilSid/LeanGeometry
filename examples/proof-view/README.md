# Read a mathematical argument beside Lean

Try [the disappearing plane](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex#L31-L37).
The source splits the time interval into cases. The
[Lean proof](../../LeanGeometry/MeanCurvatureFlow/Brakke/Examples/Plane.lean#L21-L28)
combines a stationary flow with a general operation that drops its mass.
The displayed theorem covers the unit linear plane. A separate
[client](../../test/LeanGeometryTests/BrakkeMultiplicity.lean#L121-L127)
proves disappearance for every positive integer multiplicity on the same
positive-dimensional linear hyperplane. [Translations](../../roadmap/gmt-and-mcf.md#examples-and-remaining-checks)
remain open.

Why does the [reverse jump](../../LeanGeometry/MeanCurvatureFlow/Brakke/Examples/Plane.lean#L30-L46)
fail? Choose a nonnegative smooth bump positive at the origin, independent
of time. If the measure is zero before the final instant, the time integral
in Brakke’s inequality vanishes. The final weighted mass must then be at
most zero. A plane through the origin gives a strictly positive integral.
In the disappearance direction, losing mass only lowers the left side.

To explore the proof interactively, run from the root of a trusted, built checkout. Choose a fresh output path.

```sh
python3 scripts/proof_view.py examples/proof-view/plane.json ../plane.html
```

Open `../plane.html` locally. Start with the claim, idea and limits.
In the dependency graph, select `drop` to see who calls it. Choose
**Step 2** for the argument across the jump or **Read Lean proof** for
the code. **Show dependencies** returns to the graph. Arrows point to
direct references among the selected theorems. Switch from proof terms
to statement types to see how those dependencies differ. A theorem with
no displayed neighbours can still use constants outside the selection.

Search for `stationary_flow` to find both
its statement and the proof that calls it. Try `not_appearing_plane`.
The same import exposes it, yet it is absent from the three mapped proof
bodies' direct references. An indirect dependency would require a further
walk. Search for `weight_planeVarifold` to find a call inside a proof.

## Reading the evidence

- **What does the source use?** The [note](plane.json) links one pinned
  source and compares its steps with selected theorems. It is a reading
  aid. This example has no frozen source graph or independent verdict.
- **What can I import?** A strict Lean client prints each selected signature
  and its transitive axioms through the specified module. This is a sample
  of names, not an exhaustive inventory.
- **What did Lean use?** A [separate reader](../../scripts/ProofDependencies.lean)
  reads compiled types and proof terms with private data. Open either list
  to inspect direct references, including implicit arguments and instances.
  For local declarations with source ranges it also shows the Lean code.
- The [generator](../../scripts/proof_view.py) checks Lake freshness for the
  selected module and runs the indicated test. Rebuild stale modules first.
  Regenerate after changes. The report identifies the checkout and marks
  local edits. It does not certify correspondence, review or a clean axiom
  footprint. Use [formal acceptance](../../docs/acceptance.md) separately.

Optionally pass `--certificate path/to/report.md` to include an existing
unsigned certificate from `scripts/acceptance.py`. The reader checks the
report format, recorded review, matching clean revision, import and at
least one linked public client. It shows the original review alongside
the reading note. See [scope of the verdict](../../docs/acceptance.md#reading-a-certificate-alongside-a-proof).
The reader cannot authenticate a verdict. Only share reports whose
full contents, including reviewer information, may be shared.

## Optional comparisons

Prepare a page on demand for a major result or teaching example. Ordinary
roadmap work needs no JSON. Copy the small example, keeping one public import,
a test and a roadmap link. The optional `idea` gives the key insight.
Use meaningful mathematical steps. Each can link zero or more qualified theorem
names. Several steps can share a theorem. An empty list leaves coverage
unknown. `compare` selects extra visible theorems. All are checked, including
the comparison theorems. Only use trusted local modules and tests.

For a complex proof, finish [the source-only review](../../.agents/skills/build-proof-dependency-graph/SKILL.md#phase-7-validate-and-publish)
first. Retain its publication checks, then export with the same inputs and
strict flags using `--json` in place of `--check`. Put the SHA-256 of the
exact export bytes in `graph_sha256` in the note. List source IDs in the
corresponding step's `nodes` array and pass `--graph path/to/export.json`
to the reader. Required edges, alternative routes and source gaps stay
separate. Select **Source · argument** to follow the graph or open it
from a step's source links. Even unlinked nodes remain visible. The
digest binds the note to that export. The reader cannot
authenticate its origin or reconstruct the independent reviews. Keep the
reviewed source files and their evidence available. A new export requires
rechecking the links. Never modify the original graph to fit the Lean proof.
