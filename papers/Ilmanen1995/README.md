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

## Theorem 4 · Space-time integral curvature estimate (unrestricted genus)

Import `LeanGeometry.MeanCurvatureFlow.IntegralCurvature`.
Equation (11) on pp. 6 and 11 bounds $(1-\varepsilon)$ times the time-averaged integral of $\lVert A\rVert^2$ on $B_r(y)\times[t-r^2, t)$ for every $\varepsilon\gt 0$ on slicewise proper smooth mean curvature flows of 2-manifolds, without any finiteness restriction on global genus.

| Declaration in `LeanGeometry.Ilmanen1995` | Scope |
| --- | --- |
| [`unrestricted_integral_curvature_of_slicewise_proper_flow`](../../LeanGeometry/Ilmanen1995/UnrestrictedIntegralCurvature.lean) | Strong ($\varepsilon=0$) `ℝ≥0∞` bound and all-$\varepsilon\gt 0$ `EReal` equation (11) in terms of extended capped genus `materialTwiceCappedGenus ∞ univ`. |
| [`local_integral_curvature_of_slicewise_proper_flow`](../../LeanGeometry/Ilmanen1995/UnrestrictedIntegralCurvature.lean) | Finite `IntervalIntegrable` real Bochner integral bound whenever the doubled-ball cylinder genus on $B_{2r}(y)$ is finite, even if global genus is infinite. |
| [`unrestricted_integral_curvature_of_global_area_ratio`](../../LeanGeometry/Ilmanen1995/UnrestrictedIntegralCurvature.lean) | Specialization under the global initial area-ratio condition (6) across all spacetime cylinders. |

[Client tests](../../test/LeanGeometryTests/IlmanenTheorem4.lean)

## Theorem 1 · Branched conformal self-shrinker tangent flows

Import `LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker` (and `LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents` for the local unit-density sheet decomposition).
Theorem 1 on pp. 20–27 constructs a smooth conformal branched self-shrinker immersion realizing any tangent flow of a slicewise proper smooth mean curvature flow of a 2-manifold with finite capped genus and global initial area-ratio bounds, with locally finite branch set, exact fiber multiplicity counts, self-similar negative-time evolution, and non-increasing genus.

| Declaration in `LeanGeometry.Ilmanen1995` | Scope |
| --- | --- |
| [`theorem1_blowup_branched_shrinker`](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean) | Constructs the puncture-filled smooth surface and conformal branched self-shrinker immersion from an integral Gaussian blow-up and its slice selection. |
| [`theorem1_slicewise_proper_flow_branched_shrinker`](../../LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean) | End-to-end Theorem 1 directly from a slicewise proper smooth mean curvature flow with global initial area-ratio bounds and finite capped genus. |

[Client tests](../../test/LeanGeometryTests/IlmanenTheorem1.lean) · [Local sheet tests](../../test/LeanGeometryTests/IlmanenUnitComponentGraphs.lean) · [Crossing and coincident planes](../../test/LeanGeometryTests/IlmanenCrossing.lean#L756-L838)

## Theorem 2 · Smoothness of embedded tangent flows in three dimensions

Import `LeanGeometry.MeanCurvatureFlow.TangentFlow.EmbeddedSmoothness`.
Theorem 2 on pp. 27–28 proves that in ambient dimension 3 (`Module.finrank ℝ E = 3`), every tangent flow of a slicewise proper embedded (or compact initially embedded) smooth mean curvature flow of a 2-manifold is everywhere a smooth embedded self-shrinker submanifold with no branch points or isolated singularities and self-similar negative-time evolution.

| Declaration in `LeanGeometry.Ilmanen1995` | Scope |
| --- | --- |
| [`theorem2_blowup_embedded_shrinker_smooth`](../../LeanGeometry/Ilmanen1995/Theorem2EmbeddedSmoothness.lean) | Global smoothness at every support point (including the curvature concentration set) from an integral Gaussian blow-up with embedded slices in dimension 3. |
| [`theorem2_slicewise_proper_embedded_tangent_flow_smooth`](../../LeanGeometry/Ilmanen1995/Theorem2EmbeddedSmoothness.lean) | End-to-end Theorem 2 from a slicewise proper embedded smooth mean curvature flow in dimension 3. |
| [`theorem2_compact_embedded_tangent_flow_smooth`](../../LeanGeometry/Ilmanen1995/Theorem2EmbeddedSmoothness.lean) | End-to-end Theorem 2 from a compact initially embedded smooth mean curvature flow in dimension 3, using preservation of embeddedness (`compact_mcf_preserves_embeddedness`). |

[Client tests](../../test/LeanGeometryTests/IlmanenTheorem2.lean)

See the [roadmap](../../roadmap/README.md) for ongoing research across the rest of the library.
