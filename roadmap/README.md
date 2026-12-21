# LeanGeometry research roadmap

Browse by [subject](#existing-results-and-proposed-work) or start from
a [paper or set of notes](#start-from-a-source). Both paths lead to the same
mathematical work. For instance, follow the Brakke flow row or the
[GMT-stack entry](../papers/GMT-stack/README.md#local-brakke-flow) to the
[smooth-to-Brakke problem](gmt-and-mcf.md#first-joint-theorem).

Give an agent [a goal in your own words](../examples/starter/README.md#working-from-a-roadmap)
or ask it to resume from a linked gap. The [knowledge map](../docs/knowledge-map.md#topic-and-source-index)
gives imports and declarations to try.

Our current priorities are geometric measure theory (GMT), smooth mean
curvature flow (MCF) and Brakke flow. The [GMT and flow roadmap](gmt-and-mcf.md)
records the mathematical conventions and next steps.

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
| Brakke flow | [Local integral flows](../papers/GMT-stack/README.md#local-brakke-flow), whole-space transfer to PaperLib, stationary flows, mass drops and [a shrinker identity](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) | [Combine the smooth and static results](gmt-and-mcf.md#first-joint-theorem) for closed embedded flows. Extend the unit linear plane example to arbitrary affine planes with integer multiplicity. |
| Ilmanen (1995) | [Corrected Theorem 3](../papers/Ilmanen1995/README.md) for `0 < ε ≤ 1` and [individual sheet limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean) toward Theorem 1 | Resume Theorem 1 by applying the local graph and interior regularity arguments to each limiting sheet. A common subsequence across balls and global assembly remain open. See [R59–R62](../docs/research-progress.md) for the other gaps. Theorems 1, 2 and 4 remain incomplete. |

The GMT and smooth MCF tasks can advance in parallel. Once the
[first migration phase](#gradual-ilmanen-migration) is complete, Ilmanen
work can resume from the existing sheet limits while Brakke theory develops.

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

See [continuous research and its supporting procedures](agent-workflow.md) for how to
start a topic, coordinate contributions and hand off an unfinished proof.

Keep one short Markdown account of each goal under its subject. Link to
it from the relevant sources and other topics. A paragraph explaining
the goal, what is available and the next gap is often enough. Include
formulas and examples where they clarify the mathematics. Add detail
only as the work needs it. No form or separate task list is required.

Link the source edition and locations (including stable GMT-stack tags
and the source revision when available). For active goals, identify gaps
and the next test. Link each [delivered milestone](../docs/acceptance.md#choosing-milestones)
to its declaration and review evidence. [Close completed work](agent-workflow.md#closing-a-roadmap)
there. Give new goals their own scope. Update the source index when the
status or interpretation changes.

### Ilmanen milestones

The example sequence **Theorem 3 → Theorem 4 → Theorem 1 → Theorem 2**
illustrates four separate milestones. It establishes no implication
between them and leaves the current resumption plan above unchanged.
See the [source index](../papers/Ilmanen1995/README.md) for the exact
correction to Theorem 3 and the current status of each theorem.

Within Theorem 1, [individual component limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean#L44-L62)
can be reviewed separately. The [subsequence](../LeanGeometry/Ilmanen1995/UnitComponentLimits.lean#L45-L56)
may depend on the ball. The proof still needs one choice across balls. Keep
that common choice and the global argument visible as open work. Follow
the [migration boundary](#gradual-ilmanen-migration) before resuming.

## Architecture follow-up

These three implementation tasks remain open after the P1 design review.
Only the first is a prerequisite for resuming the Ilmanen proofs.

1. **Extract the shared Ilmanen foundations.** Start with the dependency of
   [smooth MCF](../LeanGeometry/MeanCurvatureFlow/Basic.lean) on
   [VectorFirstVariation](../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean).
   Follow [phase 1 and its stopping criteria](#gradual-ilmanen-migration)
   below. Preserve the old imports and names while testing the new ones
   independently. Leave the paper-specific arguments for later phases.
2. **Separate the PaperLib curvature comparison.** The upstream
   [orthogonality predicate](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/BrakkeFlow/IntegralBrakkeFlow.lean#L406-L418)
   lives in the Brakke module. Isolate the conversion that needs it
   (`LeanGeometry.Compat.toPaperLib_curvature`) from the
   [static first variation comparison](../LeanGeometry/Compat/Varifold/FirstVariation.lean).
   Keep existing clients working through a compatibility import. Check
   that the [stationary density proofs](../LeanGeometry/Compat/Varifold/Density.lean)
   can use the narrower dependency and that the Brakke comparison still builds.
3. **Review topic imports as the interfaces mature.** Revisit
   [GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) and
   [MeanCurvatureFlow](../LeanGeometry/MeanCurvatureFlow.lean) first.
   Compare the imports and downstream clients with `scripts/check_imports.py`
   before and after each change. Test root compatibility and narrow imports
   separately, keep PaperLib opt-in, and update the
   [public import table](../docs/architecture.md#public-imports-and-compatibility)
   and [knowledge map](../docs/knowledge-map.md#topic-and-source-index).

## Gradual Ilmanen migration

Keep Ilmanen in the main package. This plan covers future extractions.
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

4. Update the paper index and research log with the old and new modules,
   declarations, revision, checks, outstanding gaps and next proof step.

**Stop and hand off** once the shared first variation, varifold and
rectifiability interfaces above work independently, general MCF no longer
imports paper-specific proofs for these prerequisites, and the compatibility
checks and audits pass. Preserve the corrected Theorem 3 range
`0 < ε ≤ 1` and the open status of Theorems 1, 2 and 4. Research can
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

Resume from the [individual sheet limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean).
Retain the local graph estimates, sheet separation, Gaussian unit components,
limit extraction and singularity exclusions in their current proof context.
For Theorem 1, apply interior regularity on individual sheets, find a common
subsequence across balls and assemble the global result. Keep the remaining
Theorem 2 and 4 arguments with the paper until reusable statements emerge.

## Contributing

Projects can start from a paper, a textbook or lecture notes. You can use
this roadmap to coordinate overlapping work or propose a result directly.
For a new target, identify the source statement, the prerequisites already
available and the first result another project could reuse. Follow the
[contribution guidelines](../AGENTS.md) when submitting proofs.
