# LeanGeometry research roadmap

After the architecture work, our priority is a systematic development of
geometric measure theory (GMT), smooth mean curvature flow (MCF) and Brakke
flow, guided by [Ao Sun's GMT-stack](https://github.com/aosunmath/GMT-stack).
We also plan to resume the unfinished proofs in [Ilmanen (1995)](../papers/Ilmanen1995/README.md).

A proposed first joint goal is to show that a smooth closed embedded MCF gives an
integral Brakke flow. This connects the geometry of a single time slice to
the evolution of its area measure. The smooth case gives equality. A second
example, a stationary plane that suddenly disappears, tests whether the weak
formulation allows mass loss.

## Existing results and proposed work

The source links below use the [GMT-stack revision](../papers/GMT-stack/README.md)
already cited by the library. Each row separates the available results from
the next proposed mathematical task.

| Topic | Available now | Next target and prerequisites |
| --- | --- | --- |
| GMT | [Surface varifolds](../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean) and [integrality for proper immersed surfaces](../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean) in dimension two | Develop [rectifiability, tangent planes and area](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/rectifiability.tex) for general dimensions. Use them to relate the area of a smooth embedded slice to the weight and [first variation of its varifold](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex). |
| Smooth MCF | [Huisken monotonicity](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean), [endpoint Gaussian density](../LeanGeometry/MeanCurvatureFlow/Density.lean) and [local weighted transport](../LeanGeometry/Geometry/Submanifold/Variation/VectorTransport.lean) | Derive the [transport identity](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mcf-monotonicity.tex#L4-L14) for time-dependent test functions on closed flows, then integrate it over compact time intervals. |
| Brakke flow | A [Brakke equality for a particular shrinker evolution](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) | Formalize the [boundaryless integral definition and both examples](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex#L4-L37). The smooth case needs both rows above. Check the inequality on every compact subinterval, including those crossing a mass drop. |
| Ilmanen (1995) | [Corrected Theorem 3](../papers/Ilmanen1995/README.md) for `0 < ε ≤ 1` and [individual sheet limits](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean) toward Theorem 1 | Resume Theorem 1 by applying the local graph and interior regularity arguments to each limiting sheet. A common subsequence across balls and global assembly remain open. See [R59–R62](../docs/research-progress.md) for the other gaps. Theorems 1, 2 and 4 remain incomplete. |

The GMT and smooth MCF tasks can advance in parallel. Ilmanen work can
resume from the existing sheet limits while the general Brakke theory develops.

[Tosatti–KAWA](../papers/Tosatti-KAWA/README.md) and its
[QinBridge extension](../papers/Tosatti-KAWA/QinBridge/README.md) remain in
progress. They build separately from the main library. QinBridge depends on
KAWA. Their [checklist](../papers/Tosatti-KAWA/docs/Checklist.md) tracks
which statements are complete.

## Tracking a project

Record the source edition and locations, prerequisites, open questions,
and an independently testable next result. Link each finished step to its
Lean declaration and its review record. A verified step can enter the
library while its parent project remains in progress. Update the source
index when the status or interpretation changes.

## Gradual Ilmanen migration

The [smooth flow equation](../LeanGeometry/MeanCurvatureFlow/Basic.lean)
already uses the chart mean curvature vector from
[VectorFirstVariation](../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean).
The next extraction should separate that definition and general first
variation from the special area evolution law for MCF. Check the private
lemmas used through `import all` before moving them.

1. Introduce a topic entry point for a coherent set of results.
2. Preserve existing import paths and fully qualified declaration names.
3. Identify reusable definitions and lemmas, including any restrictions on dimension or multiplicity.
4. Move small groups in dependency order, retaining the old modules as import paths.
5. Test both entry points against the same expected types and run the [whole-library audit](../test/independent/LibraryAxioms.lean) after each move, alongside the [Ilmanen checks](../test/independent/IlmanenFlowAxioms.lean).
6. Consider name changes separately once clients have migrated. Keep the [paper index](../papers/Ilmanen1995/README.md) current throughout.

## Contributing

Projects can start from a paper, a textbook or lecture notes. You can use
this roadmap to coordinate overlapping work or propose a result directly.
For a new target, identify the source statement, the prerequisites already
available and the first result another project could reuse. Follow the
[contribution guidelines](../AGENTS.md) when submitting proofs.
