# Ilmanen (1995) · Local curvature and tangent flows

Tom Ilmanen, [*Singularities of Mean Curvature Flow of Surfaces*](https://arxiv.org/pdf/2601.21133v1#page=6), 1995 Preliminary Version, comparison copy arXiv:2601.21133v1. Page numbers refer to the printed text.

## Corrected Theorem 3

Import `LeanGeometry.Geometry.Submanifold.CurvatureEstimate`.
Equation (10) on p. 6 bounds $(1-\varepsilon)$ times the integral of $\lVert A\rVert^2$ on the unit ball using the mean curvature energy, genus and area ratio on the larger ball. The area ratio takes the supremum of $\mu(F^{-1}(B_s(y)))/(\pi s^2)$ for $0\lt s\le R$.
The proof retains the constants and component correction for **$0\lt \varepsilon\le 1$**.
The printed range $\varepsilon\gt 0$ fails on the flat open disk for $R=2$ and $\varepsilon=13$. See the [calculation and sign issue](../../docs/research-progress.md#ilmanen-1995--corrected-theorem-3).

The main result takes a $C^3$ immersion of a surface without boundary into an open ball of radius $R\gt 1$, proper as a map to that ball. The ambient space is any finite-dimensional real inner product space. The material surface may be empty. Induced area counts preimages. No flow equation is required.
The correction counts components of the **whole surface** meeting the unit ball. Twice the [capped genus](../../LeanGeometry/Ilmanen1995/CompactSurfaceGenus.lean#L188-L199) uses the supremum of the nonnegative part of $2c-b-\chi$ on compact $C^2$ subsurfaces with mod-2 Euler characteristic and $c$ components and $b$ boundary components. A general equivalence with gluing disks is outside this result.

| Declaration in `LeanGeometry.Ilmanen1995` | Scope |
| --- | --- |
| [`correctedLocalCurvatureEstimate_of_smoothImmersion`](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113) | Constructs the geometric data from the immersion. Moves the finite component correction to the left to allow extended nonnegative integrals. |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L43) | Real-valued chart version under finite bounds on energy, area ratio and capped genus. |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L91) | Extended chart version. |

The [chart versions](../../LeanGeometry/Ilmanen1995/RelativeImmersedSurfaceSlice.lean#L27) require nonempty material because they supply inverse maps. Equation (9) is used on regular spherical cuts. The reviewed scope does not include a separate theorem for arbitrary compact immersions.
[PR #5](https://github.com/FilSid/LeanGeometry/pull/5) · [Empty surface and disk clients](../../test/LeanGeometryTests/IlmanenSmoothImmersion.lean#L126-L156) · [Direct module](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean)

## Partial results toward Theorems 1, 2 and 4

- **Local sheets.** Import `LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents`.
  Outside concentration, a [local decomposition](../../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean#L44-L62) counts unit-density components through a point, including coincident labels.
  The [further subsequence](../../test/LeanGeometryTests/IlmanenUnitComponents.lean#L23-L62) can depend on the ball. [Crossing and coincident planes](../../test/LeanGeometryTests/IlmanenCrossing.lean#L708-L754) illustrate why counting sheets matters.
- **Embedded flows.** The [graph comparison](../../LeanGeometry/Ilmanen1995/EmbeddedShrinkerGraphLimits.lean#L72) assumes local graph data. Constructing those graphs from a blow-up and proving global regularity remain open.
- **Space-time curvature.** The [cylinder estimate](../../LeanGeometry/Ilmanen1995/SlicewiseIntegralCurvature.lean#L44-L66) covers smooth flows proper on each slice, under centered initial area control and a finite capped genus bound. Here (11) allows all $\varepsilon\gt 0$. The unrestricted genus case remains open.

See the [roadmap](../../roadmap/README.md) for ongoing research.

## Shared foundations

These results keep their names in `LeanGeometry.Ilmanen1995`. Each original
import still exports the declarations moved from it. Use the subject paths
below to avoid loading the paper proofs.

| Original modules under `Ilmanen1995` | Subject modules and preserved scope |
| --- | --- |
| [MaterialSecondFundamental](../../LeanGeometry/Ilmanen1995/MaterialSecondFundamental.lean) | [SecondDerivative](../../LeanGeometry/Analysis/Calculus/SecondDerivative.lean) gives `fderiv₂_chart_comp` for real normed spaces. |
| [VectorFirstVariation](../../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean) | [MeanCurvature](../../LeanGeometry/Geometry/Submanifold/MeanCurvature.lean) takes the full normal trace. [Chart](../../LeanGeometry/Geometry/Submanifold/Variation/Chart.lean) gives divergence, cutoff variation, density regularity and evolution with arbitrary velocity. [ChartArea](../../LeanGeometry/MeanCurvatureFlow/ChartArea.lean) specializes to velocity equal to the mean curvature vector. |
| [SurfaceVarifold](../../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean), [LowDefectSurfaceSlice](../../LeanGeometry/Ilmanen1995/LowDefectSurfaceSlice.lean) | [Surface](../../LeanGeometry/GMT/Varifold/Surface.lean) gives two-plane projections, normal displacement and material mass with multiplicity. |
| [MaterialVarifoldFirstVariation](../../LeanGeometry/Ilmanen1995/MaterialVarifoldFirstVariation.lean), [WeakVarifoldFirstVariation](../../LeanGeometry/Ilmanen1995/WeakVarifoldFirstVariation.lean), [StaticShrinkerSpatialTangents](../../LeanGeometry/Ilmanen1995/StaticShrinkerSpatialTangents.lean) | [SurfaceVariation](../../LeanGeometry/GMT/Varifold/SurfaceVariation.lean) defines the projection trace and first variation. Stationarity tests every compactly supported C¹ ambient vector field. |
| [IntegralSurfaceVarifold](../../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean), [StrongTangentOfLowDefect](../../LeanGeometry/Ilmanen1995/StrongTangentOfLowDefect.lean), [StrongTangentProjectionPatches](../../LeanGeometry/Ilmanen1995/StrongTangentProjectionPatches.lean) | [Surface tangency](../../LeanGeometry/GMT/Rectifiable/Surface.lean) distinguishes the relative cone condition with two-sided density bounds from control of all secants. [IntegralSurface](../../LeanGeometry/GMT/Varifold/IntegralSurface.lean) uses the former. [SurfacePatches](../../LeanGeometry/GMT/Rectifiable/SurfacePatches.lean) uses the latter to construct a countable Lipschitz cover. |
| [BrakkeTestSlope](../../LeanGeometry/Ilmanen1995/BrakkeTestSlope.lean) | [SquaredCutoff](../../LeanGeometry/MeanCurvatureFlow/Brakke/SquaredCutoff.lean) proves the pointwise bound even at cutoff zeros. The integrated bound assumes the derivative formula. |

Compare the [old](../../test/LeanGeometryTests/IlmanenChartLegacy.lean) and
[new](../../test/LeanGeometryTests/ChartFoundations.lean) chart clients,
the [old](../../test/LeanGeometryTests/IlmanenFoundations.lean) and
[new](../../test/LeanGeometryTests/SurfaceFoundations.lean) surface clients,
and the [root import](../../test/LeanGeometryTests/GeometryRoot.lean).
