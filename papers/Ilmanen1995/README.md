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
  Outside concentration, a [local decomposition](../../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean#L44-L62) counts unit-density components through a point, including coincident labels, and [each individual sheet](../../LeanGeometry/Ilmanen1995/UnitComponentSmoothGraphs.lean#L201-L225) carries smooth projected self-shrinker graph patches, uniform small-scale tangent height bounds, unique strong tangent planes and negative-time self-similar classical mean curvature flow evolution.
  The [further subsequence](../../test/LeanGeometryTests/IlmanenUnitComponentGraphs.lean#L29-L77) can still depend on the ball. [Crossing and coincident planes](../../test/LeanGeometryTests/IlmanenCrossing.lean#L756-L838) illustrate how distinct smooth sheets coexist at a transverse crossing where no single whole-support graph exists.
- **Embedded flows.** The [graph comparison](../../LeanGeometry/Ilmanen1995/EmbeddedShrinkerGraphLimits.lean#L72) assumes local graph data. Constructing those graphs from a blow-up and proving global regularity remain open.
- **Space-time curvature.** The [cylinder estimate](../../LeanGeometry/Ilmanen1995/SlicewiseIntegralCurvature.lean#L44-L66) covers smooth flows proper on each slice, under centered initial area control and a finite capped genus bound. Here (11) allows all $\varepsilon\gt 0$. The unrestricted genus case remains open.

See the [roadmap](../../roadmap/README.md) for ongoing research.
