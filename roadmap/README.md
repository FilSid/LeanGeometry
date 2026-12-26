# LeanGeometry research roadmap

Browse by [subject](#existing-results-and-proposed-work) or start from
a [paper or set of notes](#start-from-a-source). Both paths lead to the same
mathematical work. For instance, follow the Brakke flow row or the
[GMT-stack entry](../papers/GMT-stack/README.md#local-brakke-flow) to the
[smooth-to-Brakke problem](gmt-and-mcf.md#first-joint-theorem).

Find a [first contribution or a research problem](#contributing).
Give an agent [a goal in your own words](../examples/starter/README.md#working-from-a-roadmap)
or ask it to resume from a linked gap. The [knowledge map](../docs/knowledge-map.md#topic-and-source-index)
gives imports and declarations to try.

Our current priorities are geometric measure theory (GMT), smooth mean
curvature flow (MCF) and Brakke flow. The [GMT and flow roadmap](gmt-and-mcf.md)
records the mathematical conventions and next steps.

For the merged refactor and its verification limits, see [P6](#p6-integration-and-recovery).

Our first joint goal is [Proposition 14.6.2](https://aosunmath.github.io/GMT-stack/tag/8F7B94661BFD/).
Show that a smooth closed embedded MCF gives an
integral Brakke flow. This connects the geometry of a single time slice to
the evolution of its area measure. The smooth case gives equality. The [plane examples](../test/LeanGeometryTests/BrakkePlane.lean)
already distinguish mass loss from spontaneous creation at a time endpoint.

## Existing results and proposed work

The source links below use the [GMT-stack revision](../papers/GMT-stack/README.md)
already cited by the library. Each row separates the available results from
the next proposed mathematical task.

| Topic | Available now | Next target and prerequisites |
| --- | --- | --- |
| GMT | [Flat tangents, density, varifolds and first variation](../papers/GMT-stack/README.md#local-gmt) in general dimension and [proper immersed surfaces](../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean) in dimension two | [Prove unit blow-up almost everywhere](gmt-and-mcf.md#resuming-the-tangent-plane-problem) for rectifiable carriers, identify smooth embedded area and prove the general first variation decomposition. |
| Smooth MCF | [Huisken monotonicity](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean), [endpoint Gaussian density](../LeanGeometry/MeanCurvatureFlow/Density.lean) and [local weighted transport](../LeanGeometry/Geometry/Submanifold/Variation/VectorTransport.lean) | Derive the [transport identity](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mcf-monotonicity.tex#L4-L14) for time-dependent test functions on closed flows, then integrate it over compact time intervals. |
| Brakke flow | [Local integral flows](../papers/GMT-stack/README.md#local-brakke-flow), whole-space transfer to PaperLib, stationary flows, mass drops and [a shrinker identity](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) | [Combine the smooth and static results](gmt-and-mcf.md#first-joint-theorem) for closed embedded flows. Extend the [positive integer multiplicity test](../test/LeanGeometryTests/BrakkeMultiplicity.lean#L121-L127) from linear to translated hyperplanes. |
| Ilmanen (1995) | [Corrected Theorem 3](../papers/Ilmanen1995/README.md) for `0 < ε ≤ 1` and [individual sheet limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean) toward Theorem 1 | Resume Theorem 1 by applying the local graph and interior regularity arguments to each limiting sheet. A common subsequence across balls and global assembly remain open. See [R59–R62](../docs/research-progress.md) for the other gaps. Theorems 1, 2 and 4 remain incomplete. |

The GMT and smooth MCF tasks can advance in parallel. The
[shared foundations](#gradual-ilmanen-migration) are now available
independently of the paper proofs. The next Ilmanen step starts from
the existing sheet limits.

## Start from a source

- [Ao Sun's GMT-stack](../papers/GMT-stack/README.md) is the main guide
  for GMT and flows. Follow the links from the definitions to the open
  [comparison theorem](gmt-and-mcf.md#first-joint-theorem).
- [Ilmanen (1995)](../papers/Ilmanen1995/README.md) leads to the
  [milestones and remaining work](#ilmanen-milestones).
- For previous results, see [Huisken (1990)](../papers/Huisken1990/README.md)
  and [De Lellis and Spadaro](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md).

[Tosatti–KAWA](../papers/Tosatti-KAWA/README.md) and its
[QinBridge extension](../papers/Tosatti-KAWA/QinBridge/README.md) remain in
progress. They build separately from the main library. QinBridge depends on
KAWA. Their [checklist](../papers/Tosatti-KAWA/docs/Checklist.md) tracks
which statements are complete.

## Tracking a project

For a sustained project keep [one short handoff](agent-workflow.md#p26-leave-a-short-usable-handoff)
on its topic page. Other subjects and sources can link there. See
[closing a roadmap](agent-workflow.md#closing-a-roadmap) for accepted goals.

### Ilmanen milestones

The example sequence **Theorem 3 → Theorem 4 → Theorem 1 → Theorem 2**
illustrates four separate milestones. It establishes no implication
between them and leaves the current resumption plan above unchanged.
See the [source index](../papers/Ilmanen1995/README.md) for the exact
correction to Theorem 3 and the current status of each theorem.

Within Theorem 1, [individual component limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean#L44-L62)
can be reviewed separately. The [subsequence](../LeanGeometry/Ilmanen1995/UnitComponentLimits.lean#L45-L56)
may depend on the ball. The proof still needs one choice across balls. Keep
that common choice and the global argument visible as open work. Use the
[subject imports](#gradual-ilmanen-migration) when resuming.

## P6 integration and recovery

[PR #27](https://github.com/FilSid/LeanGeometry/pull/27) merged on
2026-12-24. The [final scope](https://github.com/FilSid/LeanGeometry/blob/5046501c6917de84c3ed6d3d2c6f55991253511c/bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/claims66.txt)
covers **107 distinct targets** in 27 main-library certificates, including
[unit tangent transfer](gmt-and-mcf.md#resuming-the-tangent-plane-problem).
Starter has a separate report. The earlier 106-target review belongs to
`f919e7f`. The [scope audit](https://github.com/FilSid/LeanGeometry/blob/5046501c6917de84c3ed6d3d2c6f55991253511c/bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/audit/scope.md)
compared all 287 changed paths with the final inventory.

- **Before merge**, local reviews and certificates covered `bd30a18`.
  The [replacement PR run](https://github.com/FilSid/LeanGeometry/actions/runs/51551415729)
  passed on test merge `9060b41`.
- **At merge**, the maintainer merged `dd0a3ff` at 11:32 UTC. The proposed
  head and both merges share tree `b0ecbc1d9922c04fa1ab81e1050a1fd1523f315e`.
- **After merge**, [main CI](https://github.com/FilSid/LeanGeometry/actions/runs/51576098176)
  passed. The [hosted review](https://github.com/FilSid/LeanGeometry/tree/5046501c6917de84c3ed6d3d2c6f55991253511c/bd30a18bb0b18f50246950ae7875d183c7bd6527/hosted)
  was archived afterwards. This retrospective check cannot serve as a
  pre-merge approval. The subsequent `6230611` changed only the README.
- **Provenance limit.** The [build record](https://github.com/FilSid/LeanGeometry/blob/5046501c6917de84c3ed6d3d2c6f55991253511c/bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/provenance.md)
  identifies 5,299 official Mathlib archives. The link to their producers'
  strict job results is incomplete. Apply the [provenance rule](../docs/acceptance.md#build-provenance)
  before reusing them for formal acceptance.

A new task on 2026-12-26 verified the published LG4 image at `6230611`
before edits or recovery. The no-rebuild check, combined import, hot
build and tests passed. This check covers the prepared root project at
that revision. Recheck the image after future updates.

For historical replay fetch both histories, export the pinned evidence
into an empty directory and verify its manifest. Match the source, base
and locks before following the snapshot's `formal/README.md`.

| Role | Commit |
| --- | --- |
| Comparison base | `2b22c85444be823e052204b37bd1d9298de13c69` |
| Reviewed source | `bd30a18bb0b18f50246950ae7875d183c7bd6527` |
| [Evidence](https://github.com/FilSid/LeanGeometry/tree/5046501c6917de84c3ed6d3d2c6f55991253511c) | `5046501c6917de84c3ed6d3d2c6f55991253511c` |

```bash
set -euo pipefail
git fetch origin main evidence/p6
snapshot=$(mktemp -d)
git archive 5046501c6917de84c3ed6d3d2c6f55991253511c | tar -xC "$snapshot"
(cd "$snapshot" && sha256sum --quiet -c SHA256SUMS)
```

The [continuation trial](agent-workflow.md#p64-unit-tangent-transfer-trial)
used one host. The [independent-host procedure](https://github.com/FilSid/LeanGeometry/blob/5046501c6917de84c3ed6d3d2c6f55991253511c/f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md)
still needs a separate machine. Use the merged commit `dd0a3ff` to check
baseline ancestry if the development branch has gone away. Preserve a
verified copy outside the working environment. Long-term protected
storage and an end-to-end speedup remain open.

## Long-term direction

- Keep geometry interoperable with Mathlib, Tau Ceti, PaperLib, OpenGA and Qin
  through shared definitions, explicit comparisons and tested imports.
- Keep the links between sources, names, hypotheses, applications and
  counterexamples readable by future mathematical research agents as well as people.
- Make proofs and research decisions transferable across maintainers,
  models, platforms and machines. Preserve enough context to resume from
  the last checked step without any one person's working environment.

## Architecture follow-up

[GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) exports the general
theory and retains the old proper-immersion theorem. For lighter imports
see the [public import table](../docs/architecture.md#public-imports-and-compatibility).
Keep [smooth flow](../LeanGeometry/MeanCurvatureFlow.lean) and
[local weak flow](../LeanGeometry/MeanCurvatureFlow/Brakke.lean) available
separately. A comparison between these notions remains a research goal.

## Gradual Ilmanen migration

Keep Ilmanen in the main package. Follow the [R50–R52 comparison](../docs/ilmanen-migration.md)
and the [research log](../docs/research-progress.md) for earlier stages.

### 1. Extract shared foundations before resuming research

The [paper index](../papers/Ilmanen1995/README.md#shared-foundations)
maps the first batch to its subject modules. The chart chain rule,
vector curvature, first variation and area evolution no longer bring
Ilmanen proofs into smooth MCF. Surface varifolds, tangency, projection
patches and squared-cutoff bounds can also be imported independently.
The corrected Theorem 3 range remains `0 < ε ≤ 1`. Theorems 1, 2 and 4
remain open.

For each later batch, use [the import checker](../docs/architecture.md#import-checks-and-verification)
to compare the affected clients. Follow private helpers across `import all`,
including `inverse_projection_patch` and `integral_cutoff_divergence_on_open`.
Keep one implementation and re-export existing names from the old paths.
Run separate old, new and root clients with expected types and `assert_no_sorry`,
the strict build and tests, and the library and subject axiom audits.
Update the paper index and name the next mathematical step.

### 2. Migrate as the corresponding theory becomes available

| Prerequisite | Move when ready |
| --- | --- |
| General integral varifolds and tangent comparison | Integrality of proper immersed surfaces and identification of image tangents |
| Area formula and the smooth submanifold comparison | Multiplicity and local area estimates |
| Varifold convergence | Continuity of first variation on fixed test fields |
| Spacetime rescaling and blow-ups | Parabolic rescaling, tangent cones and tangent flows |
| General Brakke and Gaussian interfaces | Shrinker Brakke equality with its original test class, and local Gaussian estimates |

### 3. Keep unfinished paper arguments with the research

Resume from the [individual sheet limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean).
Retain the local graph estimates, sheet separation, Gaussian unit components,
limit extraction and singularity exclusions in their current proof context.
For Theorem 1, apply interior regularity on individual sheets, find a common
subsequence across balls and assemble the global result. Keep the remaining
Theorem 2 and 4 arguments with the paper until reusable statements emerge.

## Contributing

Choose a question by background. These are starting points, not prerequisites
for proposing work elsewhere in geometry.

| Background | Possible contribution | What it enables |
| --- | --- | --- |
| First visit, no Lean needed | Compare the [Ilmanen range correction](../ERRATA.md#ilmanen) with a cited edition or later correction. [Report](../CONTRIBUTING.md#mathematical-feedback) any discrepancy with a page reference. | A more precise source comparison for users of the estimate. |
| First Lean example | Adapt the [Gaussian example](../examples/starter/README.md) to compare two ordered weights at one time before extinction. Use positivity to explain which inequalities persist. | A small application of the kernel with an explicit time hypothesis. |
| Measure theory and analysis | Use [transfer from a piece](../papers/GMT-stack/README.md#unit-tangent-transfer) after proving unit blow-up on a regular graph at area density points. | A step toward almost-everywhere tangents for rectifiable sets. |
| Geometric analysis | Start from [slice rectifiability](../test/LeanGeometryTests/SliceRectifiability.lean) and show that the [pushforward of induced area](../test/LeanGeometryTests/FixedTimeSlice.lean#L27-L29) equals normalized Hausdorff measure restricted to the image of an embedded slice. | The fixed-time part of [smooth MCF to Brakke flow](gmt-and-mcf.md#first-joint-theorem). |
| Research in GMT | [Construct the first variation decomposition](gmt-and-mcf.md#first-variation) from local boundedness using vector measures and polar decomposition. | Generalized curvature including the singular boundary term. |

Projects can start from a paper, a textbook or lecture notes. You can use
this roadmap to coordinate overlapping work or propose a result directly.
For a new target, identify the source statement, the prerequisites already
available and the first result another project could reuse. Follow the
[contribution guidelines](../CONTRIBUTING.md) when submitting proofs.
