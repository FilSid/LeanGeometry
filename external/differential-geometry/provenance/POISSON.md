# Poisson dependencies in the shared environment

Use the same [pinned release](../UPSTREAM.md) for all maintained
imports. Compare to the original blobs in the [map](../SOURCE_MAP.json).
The [isolated experiment](../../../roadmap/p8-results.md#isolated-poisson-experiment)
identified the following collisions by compiled name and resolved use.
The existing provider is Tau Ceti except for
`CovariantDerivative.trivial_contMDiff` in `LeanGeometry.Imports.Bundles`.
The last column omits the `DifferentialGeometry.` prefix.

| Existing name | Qin name | Qin module |
| --- | --- | --- |
| `Bundle.ContMDiffRiemannianMetric.pullback` | `Bundle.ContMDiffRiemannianMetric.qinPullback` | `Geometry.Metric.Pullback.FinitePullbackMetric` |
| `Bundle.ContMDiffRiemannianMetric.pullback_inner` | `Bundle.ContMDiffRiemannianMetric.qinPullback_inner` | `Geometry.Metric.Pullback.FinitePullbackMetric` |
| `ContMDiff.clm_bundle_comp` | `ContMDiff.qinClm_bundle_comp` | `Geometry.Bundle.Hom` |
| `ContMDiff.clm_bundle_inverse` | `ContMDiff.qinClm_bundle_inverse` | `Geometry.Bundle.Equiv` |
| `ContMDiffAt.clm_bundle_comp` | `ContMDiffAt.qinClm_bundle_comp` | `Geometry.Bundle.Hom` |
| `ContMDiffAt.clm_bundle_inverse` | `ContMDiffAt.qinClm_bundle_inverse` | `Geometry.Bundle.Equiv` |
| `ContMDiffOn.clm_bundle_inverse` | `ContMDiffOn.qinClm_bundle_inverse` | `Geometry.Bundle.Equiv` |
| `ContMDiffSection.instModuleContMDiffMap` | `ContMDiffSection.qinInstModuleContMDiffMap` | `Geometry.Bundle.Section` |
| `ContMDiffSection.instSMulContMDiffMap` | `ContMDiffSection.qinInstSMulContMDiffMap` | `Geometry.Bundle.Section` |
| `ContMDiffWithinAt.clm_bundle_flip` | `ContMDiffWithinAt.qinClm_bundle_flip` | `Geometry.Bundle.Hom` |
| `ContMDiffWithinAt.clm_bundle_inverse` | `ContMDiffWithinAt.qinClm_bundle_inverse` | `Geometry.Bundle.Equiv` |
| `ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap` | `ContinuousAlternatingMap.qinCompContinuousLinearMap_compContinuousLinearMap` | `Geometry.TensorField.Alternating.Composition` |
| `ContinuousMultilinearMap.alternatizationCLM` | `ContinuousMultilinearMap.qinAlternatizationCLM` | `Geometry.TensorField.Alternating.Composition` |
| `CovariantDerivative.trivial` | `CovariantDerivative.qinTrivial` | `Geometry.Connection.Trivial` |
| `CovariantDerivative.trivial_apply` | `CovariantDerivative.qinTrivial_apply` | `Geometry.Connection.Trivial` |
| `CovariantDerivative.trivial_contMDiff` | `CovariantDerivative.qinTrivial_contMDiff` | `Geometry.Connection.Trivial` |
| `Equiv.Perm.blockPerm` | `Equiv.Perm.qinBlockPerm` | `Analysis.Multilinear.Alternating.Reindexing.Permutation` |
| `Equiv.Perm.sign_blockPerm` | `Equiv.Perm.qinSign_blockPerm` | `Analysis.Multilinear.Alternating.Reindexing.Permutation` |
| `LocallyLipschitzOn.ae_differentiableWithinAt_of_mem` | `LocallyLipschitzOn.qinAe_differentiableWithinAt_of_mem` | `Analysis.Calculus.Derivative.LocallyLipschitz` |
| `MDifferentiableAt.clm_bundle_comp` | `MDifferentiableAt.qinClm_bundle_comp` | `Geometry.Bundle.Hom` |
| `MDifferentiableWithinAt.clm_bundle_comp` | `MDifferentiableWithinAt.qinClm_bundle_comp` | `Geometry.Bundle.Hom` |
| `Matrix.contDiff_det` | `Matrix.qinContDiff_det` | `Analysis.Matrix.Determinant` |
| `Matrix.fderiv_det_apply` | `Matrix.qinFderiv_det_apply` | `Analysis.Matrix.Determinant` |
| `PartialDiffeomorph.trans_source` | `PartialDiffeomorph.qinTrans_source` | `Topology.Manifold.PartialDiffeomorphTrans` |
| `PartialDiffeomorph.trans_target` | `PartialDiffeomorph.qinTrans_target` | `Topology.Manifold.PartialDiffeomorphTrans` |

The two declarations in a row need separate checks. In particular,
the alternatization normalization and the expression for the target
of a composed chart differ. Pullback uses three regularity orders
in Qin. The trivial connection has different explicit arguments.
Keep distinct statements for maps between normable and seminormed
bundles. A section linear map elaborated using one module structure
may need transport by extensionality when used with the other.
Test both import orders, with and without a metric, before changing
any [priority](../MODIFICATIONS.md). Retain the explicit simplex
import in module mode. Do not import the archived umbrella.
