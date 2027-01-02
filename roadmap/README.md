# LeanGeometry research roadmap

LeanGeometry is a library of mathematical theorems for geometry research.
Its purpose is to make results reliable to use, easy to extend and
available to researchers while the library is still growing. Start
from the question at hand. A useful contribution may be one lemma
that lets the next proof use a theorem under its actual hypotheses.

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

**Current work** · [P8 plan and handoff](p8-architecture.md#current-task).
See the [revision records](https://github.com/FilSid/LeanGeometry/blob/evidence/p8/README.md) for verification and delivery status.
The [historical dispositions](p8-workflow.md#historical-dispositions)
assign each of 104 findings to one outcome or stage.
See the [P7 closing record](p7-upstreams.md) for the migration baseline.
Keep [P6](#p6-integration-and-recovery) for historical replay.

Our first joint goal is [Proposition 14.6.2](https://aosunmath.github.io/GMT-stack/tag/8F7B94661BFD/).
Show that a smooth closed embedded MCF gives an
integral Brakke flow. This connects the geometry of a single time slice to
the evolution of its area measure. The smooth case gives equality. The [plane examples](../test/LeanGeometryTests/BrakkePlane.lean)
already distinguish mass loss from spontaneous creation at a time endpoint.

## Delivery sequence

| Stage | Entry condition and deliverable |
| --- | --- |
| [P7-Plan](p7-upstreams.md#publishing-and-resuming) | Start from current main. Verify the remote plan and recover all four stages from it. |
| [P7.0 handoff](p7-upstreams.md#p70-handoff) | Verify the separate maintainer merge and replay the complete PR checks on current main before any migration or acceptance changes. |
| [P7.1a through P7-Final](p7-upstreams.md#milestones-and-evidence) | Preserve the public mathematics while changing upstream sources. Verify and push the whole revision as the P8-W baseline. Keep the original migration evidence tied to its revision. |
| [P8-W0 through W4](p8-workflow.md#approved-sequence) | Compare the two audits, saved work and #29 against P7. Test mandatory AGENTS.md discovery, fresh independent source review, recovery and delivery from a fork. Require passing and failing controls and a real cross-model handoff on unseen mathematics. |
| [P8.0 through P8.5](p8-architecture.md) | After W4, port shared foundations, move comparisons to Bridges and integrate KAWA and QinBridge by subject. Verify replacements in joint hosted CI before retiring the child then the parent. Simplify everyday contributions and verify the full migration before closing development at P8.5. |

P8.5 closes this development effort. The [open research directions](gmt-and-mcf.md#open-research-directions)
include Proposition 14.6.2 and the remaining Ilmanen questions.
They are available for future research across and beyond the current
priority subjects. Follow the [publication decision](p7-upstreams.md#publication-decision).
Keep one current handoff and follow the [publication and language rules](p7-upstreams.md#publishing-and-resuming)
across stages and collaborating sessions.

## Existing results and proposed work

The source links below use the [GMT-stack revision](../papers/GMT-stack/README.md)
already cited by the library. Each row separates the available results from
the next proposed mathematical task.

| Topic | Available now | Next target and prerequisites |
| --- | --- | --- |
| GMT | [Flat tangents, density, varifolds and first variation](../papers/GMT-stack/README.md#local-gmt) in general dimension and [proper immersed surfaces](../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean) in dimension two | [Prove unit blow-up almost everywhere](gmt-and-mcf.md#resuming-the-tangent-plane-problem) for rectifiable carriers, identify smooth embedded area and prove the general first variation decomposition. |
| Smooth MCF | [Huisken monotonicity](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean), [endpoint Gaussian density](../LeanGeometry/MeanCurvatureFlow/Density.lean) and [local weighted transport](../LeanGeometry/Geometry/Submanifold/Variation/VectorTransport.lean) | Derive the [transport identity](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mcf-monotonicity.tex#L4-L14) for time-dependent test functions on closed flows, then integrate it over compact time intervals. |
| Brakke flow | [Local integral flows](../papers/GMT-stack/README.md#local-brakke-flow), whole-space transfer to PaperLib, stationary flows, mass drops and [a shrinker identity](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) | [Combine the smooth and static results](gmt-and-mcf.md#first-joint-theorem) for closed embedded flows. Extend the [positive integer multiplicity test](../test/LeanGeometryTests/BrakkeMultiplicity.lean#L121-L127) from linear to translated hyperplanes. |
| Ilmanen (1995) | [Theorem 1(i)–(iii) and uniform estimates](../papers/Ilmanen1995/README.md#quantitative-selection), [Theorem 3](../papers/Ilmanen1995/README.md#corrected-theorem-3) for `0 < ε ≤ 3` on `[1,R]` and Theorem 4 for all positive parameters | [Theorem 2](../papers/Ilmanen1995/README.md#coverage-table) is deferred. Preservation of embedding remains open for noncompact data. |

The GMT and smooth MCF tasks can advance in parallel. Once the
[first migration phase](#gradual-ilmanen-migration) is complete, Ilmanen
work on the material comparison can proceed alongside Brakke theory.

## Start from a source

- [Ao Sun's GMT-stack](../papers/GMT-stack/README.md) is the main guide
  for GMT and flows. Follow the links from the definitions to the open
  [comparison theorem](gmt-and-mcf.md#first-joint-theorem).
- [Ilmanen (1995)](../papers/Ilmanen1995/README.md) leads to the
  [milestones and remaining work](#ilmanen-milestones).
- For previous results, see [Huisken (1990)](../papers/Huisken1990/README.md)
  and [De Lellis and Spadaro](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md).

[Tosatti–KAWA](../papers/Tosatti-KAWA/README.md) and the
[elliptic extension](../papers/Tosatti-KAWA/QinBridge/README.md)
use the [main library](../docs/kawa-imports.md). Their
[checklist](../papers/Tosatti-KAWA/docs/Checklist.md) tracks complete
results, corrections and outstanding mathematics.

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

Within Theorem 1, the [individual sheet extraction](../LeanGeometry/Ilmanen1995/UnitComponentLimits.lean#L45-L56)
may depend on a ball. The [joint diagonal](../LeanGeometry/Ilmanen1995/BlowupAtlasDiagonalization.lean)
and [regular atlas](../LeanGeometry/Ilmanen1995/BlowupChartAtlasOverlap.lean)
are separate results. The [filled comparison](../LeanGeometry/Ilmanen1995/AtlasFilledComparison.lean)
covers both complete preimages on a compact region away from the exceptional set.
The [cut comparison](../LeanGeometry/Ilmanen1995/ExcisedSliceDiffeomorphism.lean)
matches the adjusted boundaries, then [stretches the ends](../LeanGeometry/Ilmanen1995/AtlasEndComparison.lean)
on the limit side. The [public client](../test/LeanGeometryTests/IlmanenTheorem1.lean)
recovers the cuts of the original physical maps on one subsequence.
The [comparison immersions and annuli](../papers/Ilmanen1995/README.md#material-immersions-and-annuli)
use the same filling at all stages. The [joint client](../test/LeanGeometryTests/IlmanenTheorem1Exhaustion.lean#L112)
starts from (6), finite genus and a prescribed convergent zoom.

## P6 integration and recovery

This historical sequence records how to recover a mathematical argument,
its limits and its evidence. See the [P6 archive and PR #27 verification](https://github.com/FilSid/LeanGeometry/blob/5046501c6917de84c3ed6d3d2c6f55991253511c/README.md).
Keep each report with the revision it actually reviewed.

1. **P6.1 closed for the reviewed scope.** The [106 claims](https://github.com/FilSid/LeanGeometry/tree/b69f52c3292e2a958bca31bde1a04c6713e31c1b/f919e7f61f1fae4f7d07147ffc618a57dd9202ae)
   include the original ten, 91 candidates and five extra ownership or
   reuse checks. The review also accounted for 32 other changed library
   files. Keep the [half-plane edge](../test/LeanGeometryTests/TangentConeCompat.lean)
   distinct from the [half-weight plane](../test/LeanGeometryTests/BrakkeMultiplicity.lean).
2. **P6.2–3.** Restore these three commits together for historical replay.
   The 26 certificates and Starter report apply only to that source.
   Revisit affected conclusions and reissue evidence for a new revision.

   | Role | Commit |
   | --- | --- |
   | Comparison base | `2b22c85444be823e052204b37bd1d9298de13c69` |
   | Reviewed source | `f919e7f61f1fae4f7d07147ffc618a57dd9202ae` |
   | [Evidence](https://github.com/FilSid/LeanGeometry/tree/b69f52c3292e2a958bca31bde1a04c6713e31c1b) | `b69f52c3292e2a958bca31bde1a04c6713e31c1b` |

   Fetch `evidence/p6` or use a verified bundle. Export the **pinned**
   evidence commit with `git archive` into an empty directory. Check
   `sha256sum -c SHA256SUMS` before using the snapshot. Check the source
   and locks in the reviewed checkout. Use its matching evidence folder's
   `claims.txt` as the expected scope even if a review and its certificate
   are both missing. The [research archive](https://github.com/FilSid/LeanGeometry/tree/b69f52c3292e2a958bca31bde1a04c6713e31c1b/research)
   has separate reproduction instructions and pins.
3. **P6.2.** Keep reusable proofs in Lean, as for the [fixed-time slice](research-planning.md#fixed-time-slice).
   Preserve useful partial proofs, counterexamples and migration trials.
   Use the existing research notes to identify the next genuine gap.
4. **P6.4 with P6.2.** The [paired pilot](agent-workflow.md#p64-unit-tangent-transfer-trial)
   established same-host continuation. The [library result and next gap](gmt-and-mcf.md#resuming-the-tangent-plane-problem)
   have a separate scope from the historical 106 claims. For the next
   recovery use a new host, a full clone and a saved checkpoint. Rebuild
   from pinned upstreams, replay the prefix, then require new checked
   progress. Keep [the earlier cold replay](https://github.com/FilSid/LeanGeometry/blob/5f13d4957be2f9ca9d61eeef247a6edd44f224b4/pilot/recovery.md)
   separate from independent-machine evidence, which remains open.
5. **P6.3.** [Evidence by source revision](https://github.com/FilSid/LeanGeometry/tree/evidence/p6)
   lives outside the source tree. Find the directory named by the full
   reviewed source hash. Record the evidence commit separately. Before
   merging, verify build provenance, scope and replay from an independent
   copy. Retain both histories beyond PR edits and artifact expiry.
6. **P6.5.** Preserve [attribution and third-party terms](../README.md#credit-and-license). Use
   Hong-Rui for that contributor's commits (formerly Huang). Maintain the [homepage](../README.md) and [errata index](../ERRATA.md). Improve
   discoverability, reproducibility, feedback and onboarding. Link author errata separately from
   project findings and formalization limits. Retire redundant mechanisms
   after testing equivalent safeguards.
7. **P6.6.** Freeze a commit, repeat [formal acceptance](../docs/acceptance.md)
   including audits, Starter and affected papers, and reissue exact evidence.
   With authorization, [verify actual PR runs](mathematical-review.md#p6-follow-up)
   on the head, base and test merge, merge and verify `main`. Update LG4 separately after merge.

## Long-term direction

- Keep geometry interoperable with Mathlib, Tau Ceti, PaperLib, OpenGA and Qin
  through shared definitions, explicit comparisons and tested imports.
- Keep the links between sources, names, hypotheses, applications and
  counterexamples readable by future mathematical research agents as well as people.
- Make proofs and research decisions transferable across maintainers,
  models, platforms and machines. Preserve enough context to resume from
  the last checked step without any one person's working environment.

## Architecture follow-up

[P8.0](p8-architecture.md) has ported the first batch of these P1 targets.
Use the [current import map](../papers/Ilmanen1995/README.md#shared-foundations)
to locate the proofs. Keep the original dependencies below for comparison.

1. **Extract the shared Ilmanen foundations.** Start with the dependency of
   [smooth MCF](../LeanGeometry/MeanCurvatureFlow/Basic.lean) on
   [VectorFirstVariation](../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean).
   Follow [phase 1 and its stopping criteria](#gradual-ilmanen-migration)
   below. Preserve the old imports and names while testing the new ones
   independently. Leave the paper-specific arguments for later phases.
2. **Review topic imports as the interfaces mature.** Revisit
   [GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) and
   [MeanCurvatureFlow](../LeanGeometry/MeanCurvatureFlow.lean) first.
   Compare the imports and downstream clients with `scripts/check_imports.py`
   before and after each change. Test root compatibility and narrow imports
   separately, keep PaperLib opt-in, and correct affected entries in the
   [public import table](../docs/architecture.md#public-imports-and-compatibility)
   and [knowledge map](../docs/knowledge-map.md#topic-and-source-index).

## Gradual Ilmanen migration

Keep Ilmanen in the main package. Apply these checks to each extraction.
The [R50–R52 comparison](../docs/ilmanen-migration.md) records an earlier
migration. Check the [paper index](../papers/Ilmanen1995/README.md) and
[research log](../docs/research-progress.md) before selecting a batch.

### 1. Extract shared foundations before resuming research

Start with the chart curvature used by the [smooth flow equation](../LeanGeometry/MeanCurvatureFlow/Basic.lean).
The table gives target subjects under `LeanGeometry/`. Some already expose
historical results through imports. Track where each implementation lives.
Apply the [naming rules](../docs/architecture.md#naming) to new modules.

| Source under `Ilmanen1995/` | Extract and preserve | Target subject |
| --- | --- | --- |
| [MaterialSecondFundamental](../LeanGeometry/Ilmanen1995/MaterialSecondFundamental.lean) | The second derivative chain rule `fderiv₂_chart_comp` used by [ChartCurvature](../LeanGeometry/GMT/MeanCurvatureFlow/ChartCurvature.lean) | `Analysis/Calculus` |
| [VectorFirstVariation](../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean) | `chartMeanCurvatureVector`, `chartTangentDivergence`, cutoff first variation, area evolution for arbitrary velocity and chart area regularity. Keep the two vector MCF corollaries with the flow equation. | `Geometry/Submanifold/MeanCurvature` and `Variation` |
| [SurfaceVarifold](../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean) | `SurfacePlane`, `SurfaceVarifoldPoint`, `surfaceVarifoldMass` and `materialSurfaceVarifold`. Retain dimension two and sheet multiplicity. | `GMT/Varifold` under `Grassmannian`, `Basic`, `Weight` and `Smooth` |
| [MaterialVarifoldFirstVariation](../LeanGeometry/Ilmanen1995/MaterialVarifoldFirstVariation.lean), [WeakVarifoldFirstVariation](../LeanGeometry/Ilmanen1995/WeakVarifoldFirstVariation.lean), [StaticShrinkerSpatialTangents](../LeanGeometry/Ilmanen1995/StaticShrinkerSpatialTangents.lean) | `surfaceVarifoldDivergence`, `surfaceVarifoldFirstVariation` and `IsStationarySurfaceVarifold` with compactly supported test fields | `GMT/Varifold/FirstVariation` and `Stationary` |
| [IntegralSurfaceVarifold](../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean), [StrongTangentOfLowDefect](../LeanGeometry/Ilmanen1995/StrongTangentOfLowDefect.lean), [StrongTangentProjectionPatches](../LeanGeometry/Ilmanen1995/StrongTangentProjectionPatches.lean) | `IsCountablySurfaceRectifiable`, `HasApproximateSurfaceTangent` and `HasStrongSurfaceTangent`, then the projection patches and Lipschitz cover from strong tangents. Preserve each density and cone condition. | `GMT/Rectifiable` |
| [BrakkeTestSlope](../LeanGeometry/Ilmanen1995/BrakkeTestSlope.lean) | The pointwise estimate `squaredCutoff_firstVariation_le`. Keep derivative assumptions explicit in its applications. | `MeanCurvatureFlow/Brakke` |

**For each batch**

1. Identify the smallest coherent group and its subject entry point. Run
   `python3 scripts/check_imports.py LeanGeometry.Ilmanen1995.VectorFirstVariation`
   with the relevant module names. Inspect direct imports and private
   declarations reached via `import all`. At `4554103`, `VectorFirstVariation`
   had 20 direct library importers, including eight using `import all`,
   and affected 684 downstream library modules and 29 tests. Recompute
   the graph for the revision under review. For example, `MixedSurfaceVariation`
   uses `integral_cutoff_divergence_on_open` and `StrongTangentAreaDensity`
   uses `inverse_projection_patch`. Account for those callers in the same batch.
2. Move prerequisites first. Keep one implementation, preserve fully
   qualified public names and re-export them from the old paths. Check
   that the new entry point can stand alone without importing its legacy
   wrapper. Consider renaming separately after clients migrate.
3. Register separate clients for the old and new imports in
   [the test driver](../test/LeanGeometryTests.lean). Check the same expected
   types and `assert_no_sorry` from each. Test root visibility separately.
   Run the import check, `lake build --wfail`, `lake test --wfail` and both
   transitive axiom audits from the repository root.

   ```sh
   lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean
   lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
   ```

4. Link the old and new declarations in the paper index. Keep any next
   step on the topic roadmap.

**Stop and hand off** once the shared first variation, varifold and
rectifiability interfaces above work independently, general MCF no longer
imports paper-specific proofs for these prerequisites, and the compatibility
checks and audits pass. Preserve the corrected Theorem 3 range
`0 < ε ≤ 3`, the printed `[1,R]` and the scope in the paper index. Research can
resume while the remaining extractions proceed.

### 2. Migrate as the corresponding theory becomes available

| Prerequisite | Move when ready |
| --- | --- |
| General integral varifolds and tangent comparison | Integrality of proper immersed surfaces and identification of image tangents |
| Area formula and the smooth submanifold comparison | Multiplicity and local area estimates |
| Varifold convergence | Continuity of first variation on fixed test fields |
| Spacetime rescaling and blow-ups | Parabolic rescaling, tangent cones and tangent flows |
| General Brakke and Gaussian interfaces | Shrinker Brakke equality with its original test class, and local Gaussian estimates |

### 3. Keep unfinished paper arguments with the research

The [paper index](../papers/Ilmanen1995/README.md#coverage-table) records
the frozen statements of Theorems 1, 3 and 4 and their applications.
Keep the common diagonal, graph estimates, atlas and exact cut comparisons
together when migrating their dependencies. Theorem 2 remains open.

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
