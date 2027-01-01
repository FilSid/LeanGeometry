# Finding results by mathematical question

[Conventions](#mathematical-conventions) · [Varifold first variation](#varifold-first-variation) · [Q-valued functions](#q-valued-functions) · [Huisken monotonicity](#huisken-monotonicity-formula-and-rescaling)

This map connects mathematical questions to public imports, examples and results that are hard to find by declaration name alone. For individual lemmas, search the Lean sources.

In the upstream tables, a tested application passed an axiom check through `import LeanGeometry`. Integrated Mathlib and TauCeti links point to the 4.36.0 sources in the [root lock](../lake-manifest.json). Candidates retain the versions examined. See [upstreams.json](upstreams.json) for full parameters, licenses and checks, and the [migration record](toolchain-migration-v4.36.0.md) for the move from 4.35.0.

## Topic and source index

Each row pairs a public import with its existing Lean declaration.
Names are relative to `LeanGeometry` unless they begin with `_root_.`.
The [Kähler geometry and flow index](kawa-imports.md) maps the original
KAWA entries, including the model comparisons, the negative class supplement,
Poisson theory and volume criteria.
Follow
the source link for assumptions, corrections or outstanding work. Several
topics and references may point to the same declaration. Import the listed
modules directly for local GMT, Brakke flow and upstream comparisons.
After building the library, run
[`lake env python3 scripts/check_knowledge_map.py`](../scripts/check_knowledge_map.py)
from the repository root to check visibility through each listed import in
isolation. The source comparisons and client tests cover the intended types.

| Public import below `LeanGeometry` | Declaration | Source and scope |
| --- | --- | --- |
| [GMT.QValued.Dirichlet](../LeanGeometry/GMT/QValued/Dirichlet.lean) | `QValued.dls_theorem_0_8` | [De Lellis–Spadaro](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md), Theorem 0.8 on bounded Lipschitz domains |
| [Geometry.Submanifold.CurvatureEstimate](../LeanGeometry/Geometry/Submanifold/CurvatureEstimate.lean) | `Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion` | [Ilmanen (1995)](../papers/Ilmanen1995/README.md), a version of Theorem 3 with `0 < ε ≤ 1`, the area ratio supremum over `0 < s ≤ R` and capped Euler genus (preserved for compatibility) |
| [Geometry.Submanifold.CurvatureEstimate](../LeanGeometry/Geometry/Submanifold/CurvatureEstimate.lean) | `Ilmanen1995.theorem3_sharp_signed_Icc` | [Ilmanen (1995), corrected Theorem 3](../papers/Ilmanen1995/README.md#corrected-theorem-3). Signed (10) with the printed area ratios for every `0 < ε ≤ 3`. |
| [Geometry.Submanifold.CurvatureEstimate](../LeanGeometry/Geometry/Submanifold/CurvatureEstimate.lean) | `Ilmanen1995.theorem3_range_iff_Icc` | [Ilmanen (1995), sharp range](../papers/Ilmanen1995/README.md#corrected-theorem-3). The stronger nonnegative form holds uniformly exactly on this positive range. Flat disks violate both forms above three. |
| [Geometry.Submanifold.CurvatureEstimate](../LeanGeometry/Geometry/Submanifold/CurvatureEstimate.lean) | `Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion_Icc` | [Ilmanen (1995)](../papers/Ilmanen1995/README.md), Theorem 3 (eq. (10)) with `0 < ε ≤ 1` on the exact printed area-ratio interval `1 ≤ s ≤ R` (closes Open Question F1) |
| [GMT.Rectifiable.Density](../LeanGeometry/GMT/Rectifiable/Density.lean) | `GMT.HasUnitTangentAt.hasDensityAt` | [Unit blow-up](../papers/GMT-stack/README.md#local-gmt) gives density one |
| [GMT.Rectifiable.TangentTransfer](../LeanGeometry/GMT/Rectifiable/TangentTransfer.lean) | `GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff` | Enlarge a Borel piece by negligible area at one point. [Chart estimate and crossing lines](../test/LeanGeometryTests/TangentTransfer.lean) |
| [Bridges.Rectifiable.Cone](../LeanGeometry/Bridges/Rectifiable/Cone.lean) | `Compat.approximateTangentPlaneAt_of_unit` | [PaperLib cone criterion](../test/LeanGeometryTests/TangentConeCompat.lean) in positive dimension, with a counterexample to the converse |
| [GMT.Varifold](../LeanGeometry/GMT/Varifold.lean) | `GMT.Varifold.IsIntegralOn.rectifiable` | [General varifolds and the original surface theorem](../test/LeanGeometryTests/VarifoldTopicOnly.lean) |
| [GMT.Rectifiable.SurfacePatches](../LeanGeometry/GMT/Rectifiable/SurfacePatches.lean) | `Ilmanen1995.isCountablySurfaceRectifiable_of_strong_tangent` | [Strong tangent planes at every point](../papers/Ilmanen1995/README.md#shared-foundations) on a Borel set |
| [Geometry.Submanifold.MeanCurvature](../LeanGeometry/Geometry/Submanifold/MeanCurvature.lean) | `Ilmanen1995.chartMeanCurvatureVector` | Full normal trace in the [smooth flow equation](../test/LeanGeometryTests/MCFBasicOnly.lean) |
| [MeanCurvatureFlow.ChartArea](../LeanGeometry/MeanCurvatureFlow/ChartArea.lean) | `Ilmanen1995.hasDerivAt_integral_chartArea_of_vector_mcf` | Weighted chart area under the full vector velocity equation. [General transport](../LeanGeometry/Geometry/Submanifold/Variation/VectorTransport.lean) allows arbitrary velocity. |
| [GMT.Varifold.Basic](../LeanGeometry/GMT/Varifold/Basic.lean) | `GMT.Varifold.weight_apply` | [Values on measurable sets](../test/LeanGeometryTests/VarifoldVariation.lean#L15-L21) determine the spatial weight uniquely. The projection forgets the plane component. [Restriction via Mathlib](#varifold-restriction) |
| [GMT.Varifold.Integral](../LeanGeometry/GMT/Varifold/Integral.lean) | `GMT.Varifold.RepresentsOn.weight_eq` | [Weight of a rectifiable varifold](../papers/GMT-stack/README.md#local-gmt) including multiplicity |
| [GMT.Varifold.FirstVariation](../LeanGeometry/GMT/Varifold/FirstVariation.lean) | `GMT.Varifold.HasFirstVariationDecompositionOn.locallyBounded` | [First variation](../papers/GMT-stack/README.md#local-gmt) given the decomposition |
| [MeanCurvatureFlow.Brakke](../LeanGeometry/MeanCurvatureFlow/Brakke.lean) | `MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop` | [Local Brakke flows](../papers/GMT-stack/README.md#local-brakke-flow) permit an abrupt loss of mass |
| [Bridges.Brakke.PaperLib](../LeanGeometry/Bridges/Brakke/PaperLib.lean) | `Compat.toPaperLib_brakke` | [Whole-space comparison](../papers/GMT-stack/README.md#local-brakke-flow) from LeanGeometry to PaperLib |
| [GMT.Varifold.Surface](../LeanGeometry/GMT/Varifold/Surface.lean) | `Ilmanen1995.surfaceVarifoldMass_materialSurfaceVarifold` | [Surface varifolds](../LeanGeometry/GMT/Varifold/Surface.lean), spatial mass with multiplicity |
| [MeanCurvatureFlow.Monotonicity](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean) | `Huisken1990.SmoothHypersurfaceFlow.gaussianArea_derivative_centered` | [Huisken (1990)](../papers/Huisken1990/README.md), signed smooth hypersurface flows |
| [MeanCurvatureFlow.Density](../LeanGeometry/MeanCurvatureFlow/Density.lean) | `GMT.MeanCurvatureFlow.GeneralInitialFlow.exists_gaussianDensity` | [GMT-stack](../papers/GMT-stack/README.md), Corollary 14.4.4 with the documented initial regularity |
| [MeanCurvatureFlow.Brakke.Examples.Plane](../LeanGeometry/MeanCurvatureFlow/Brakke/Examples/Plane.lean) | `MeanCurvatureFlow.Brakke.disappearing_plane` | [At the last endpoint](../test/LeanGeometryTests/BrakkePlane.lean#L13-L23) a multiplicity-one positive-dimensional linear hyperplane may disappear. The reverse jump is excluded on the same slab. This direction needs no dimension hypotheses at the call site. The flow predicate itself requires positive dimension and codimension one. |
| [MeanCurvatureFlow.Brakke.Shrinker](../LeanGeometry/MeanCurvatureFlow/Brakke/Shrinker.lean) | `Ilmanen1995.HasRectifiableShrinkerEvolution.brakke_equality` | [Shrinker case](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) for negative times. The [general program](../roadmap/README.md) remains open. |
| [MeanCurvatureFlow.IntegralCurvature](../LeanGeometry/MeanCurvatureFlow/IntegralCurvature.lean) | `Ilmanen1995.theorem4_integral_curvature_via_local_estimate` | [Ilmanen (1995), Theorem 4](../papers/Ilmanen1995/README.md#theorem-4). From (6) through corrected (10) and the time integral of the Gaussian defect. |
| [MeanCurvatureFlow.IntegralCurvature](../LeanGeometry/MeanCurvatureFlow/IntegralCurvature.lean) | `Ilmanen1995.unrestricted_integral_curvature_of_slicewise_proper_flow` | [Ilmanen (1995)](../papers/Ilmanen1995/README.md), Theorem 4 (eq. (11)) unrestricted-genus `ℝ≥0∞` (`ε = 0`) and `EReal` (`∀ ε > 0`) forms on slicewise proper flows (local doubled-ball finite-genus real Bochner form in same module) |
| [MeanCurvatureFlow.TangentFlow.UnitComponents](../LeanGeometry/MeanCurvatureFlow/TangentFlow/UnitComponents.lean) | `Ilmanen1995.HasIntegralGaussianBlowup.unit_component_limits` | [Ilmanen (1995)](../papers/Ilmanen1995/README.md), R62 unit-density component limits toward Theorem 1 |
| [MeanCurvatureFlow.TangentFlow.UnitComponents](../LeanGeometry/MeanCurvatureFlow/TangentFlow/UnitComponents.lean) | `Ilmanen1995.HasIntegralGaussianBlowup.unit_component_smooth_graphs` | [Ilmanen (1995)](../papers/Ilmanen1995/README.md), R63 local `C^∞` self-shrinker graphs for each unit-density component limit (sharp local 3D `C_hess / (2 * r₀)` estimate; uniform-scale eq. (23) not claimed) |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.UnconditionalShrinkerAtlasData.exists_annular_ends_with_mass` | [Ilmanen (1995), Step 4](../papers/Ilmanen1995/README.md#material-immersions-and-annuli). Annuli on the regular atlas with true fiber measures, at sufficiently small radii. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_material_cuts_with_degrees` | [Ilmanen (1995), Theorem 1(i)–(iii)](../papers/Ilmanen1995/README.md#theorem-1). One exhaustion with normalized density, exceptional indices and all negative-time measures. Allows empty material. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_quantitative_exhaustion` | [Ilmanen (1995), equations (22)–(23) and Lemma 12](../papers/Ilmanen1995/README.md#quantitative-selection). The same choices also give uniform graph disks, projection comparisons and winding estimates on the filled surface for nonempty material. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_material_immersion_exhaustion_with_ends` | [Theorem 1 and the cuts on p. 25](../papers/Ilmanen1995/README.md#material-immersions-and-annuli). From (6) and finite genus on a prescribed zoom. The same filling realizes the active annuli and the comparison metrics. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_blowup_branched_shrinker` | [Ilmanen (1995), Theorem 1(i)–(iii)](../papers/Ilmanen1995/README.md#theorem-1). Integral blowup with selected material slices. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_convergent_zoom_branched_shrinker` | [Ilmanen (1995), Theorem 1(i)–(iii)](../papers/Ilmanen1995/README.md#theorem-1). A specified convergent zoom and its given limit at every negative time. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_prescribed_weak_blowup_branched_shrinker` | [Ilmanen (1995), Theorem 1(i)–(iii)](../papers/Ilmanen1995/README.md#theorem-1). Any prescribed weak area blowup. |
| [MeanCurvatureFlow.TangentFlow.BranchedShrinker](../LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean) | `Ilmanen1995.theorem1_slicewise_proper_flow_branched_shrinker` | [Ilmanen (1995), Theorem 1(i)–(iii)](../papers/Ilmanen1995/README.md#theorem-1). An arbitrary sequence of positive scales tending to zero. |
| [Geometry.Kahler.ComponentPotential](../LeanGeometry/Geometry/Kahler/ComponentPotential.lean) | `_root_.KAWA.exists_ddC_of_connected` | [Tosatti, Lemma 2.1](kawa-imports.md#what-the-imports-give-a-caller), reduction to connected existence |
| [Geometry.Kahler.Pluriharmonic](../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean) | `_root_.KAWA.potential_unique_iff_preconnected` | [Uniqueness up to one constant](kawa-imports.md#what-the-imports-give-a-caller) |
| [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) | `_root_.KAWA.ddbar_lemma_on_components` | [One smooth potential, one constant per component](kawa-imports.md#what-the-imports-give-a-caller) |
| [Geometry.Kahler.Disconnected](../LeanGeometry/Geometry/Kahler/Disconnected.lean) | `_root_.KAWA.ddbar_disjoint_union_counterexample` | [Why a single additive constant can fail](kawa-imports.md#what-the-imports-give-a-caller) |
| [Bridges.Kahler.Gradient](../LeanGeometry/Bridges/Kahler/Gradient.lean) | `_root_.KAWA.divergenceG_gradG_eq_twice_complexLaplacian` | [Real and complex Laplacian conventions](kawa-imports.md#what-the-imports-give-a-caller) |
| [Bridges.Kahler.VolumeNormalization](../LeanGeometry/Bridges/Kahler/VolumeNormalization.lean) | `_root_.KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_bounded_volume` | [Changing the volume normalization by n!](kawa-imports.md#what-the-imports-give-a-caller) |
| [KahlerRicciFlow.CalabiYau](../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) | `_root_.KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero` | [Tosatti, Proposition 6.4 for a given long-time flow](kawa-imports.md#what-the-imports-give-a-caller) |
| [Analysis.Matrix.HilbertSchmidtEstimate](../LeanGeometry/Analysis/Matrix/HilbertSchmidtEstimate.lean) | `_root_.KAWA.hilbertSchmidt_estimate` | [Tosatti, Lemma 5.18](kawa-imports.md#what-the-imports-give-a-caller), all matrix sizes |
| [KahlerRicciFlow.NegativeClass](../LeanGeometry/KahlerRicciFlow/NegativeClass.lean) | `_root_.KAWA.negative_uniform_rescaled` | [Tosatti, Theorem 5.2](kawa-imports.md#what-the-imports-give-a-caller), potentials of given flows |

## Varifold first variation

Start with a measure on pairs $(x,P)$ of a position and an unoriented
$m$-plane in a finite-dimensional real inner product space with its Borel sets. Assume [`IsOn U V`](../LeanGeometry/GMT/Varifold/Basic.lean#L25-L29).
The spatial weight vanishes outside the open set $U$ and is finite on
compact subsets of $U$. Projecting to
$x$ gives the weight $\lVert V\rVert$. [Two different planes over one point](../test/LeanGeometryTests/VarifoldVariation.lean#L113-L125)
give the same weight. For positive plane dimension a
[shrinking cutoff at an atom](../test/LeanGeometryTests/VarifoldVariation.lean#L25-L72)
gives unbounded first variation even though the test fields have norm at most one.

For a $C^1$ ambient vector field $X$ compactly supported inside the open
domain, [`GMT.Varifold.FirstVariation`](../LeanGeometry/GMT/Varifold/FirstVariation.lean)
integrates the tangential divergence, the trace of the derivative followed
by orthogonal projection. When a decomposition is given, its action is

$$
\delta V(X)=\int \operatorname{tr}(\pi_P\circ DX_x)\thinspace dV(x,P)
=-\int H\cdot X\thinspace d\lVert V\rVert+\int \nu\cdot X\thinspace d\sigma .
$$

Here $\sigma$ is positive and singular with respect to the weight and
$\nu$ has unit length $\sigma$-almost everywhere. Bounding the two
integrals on a compact set by a constant times the supremum norm of $X$ gives local
boundedness. [Constructing the decomposition in reverse](../roadmap/gmt-and-mcf.md#first-variation)
is open. In `HasMeanCurvatureOn` the generalized mean curvature accounts
for the whole variation. Vanishing singular part alone says nothing about
orthogonality to the plane, a separate condition in `HasOrthogonalMeanCurvatureOn`.

- **Stationarity.** If all these variations vanish, [`Compat.monotoneOn_massRatio_of_stationary`](../LeanGeometry/GMT/Varifold/Stationary.lean#L26)
  gives monotonicity for $0\lt r\lt R$ when the closed ball of radius $R$
  lies in the domain. This uses PaperLib's projection model and needs no
  integrality. Compare [Huisken's formula](#huisken-monotonicity-formula-and-rescaling),
  which concerns Gaussian area in time.
- **Smooth geometry.** [Material variation](../LeanGeometry/Geometry/Submanifold/Variation.lean)
  differentiates an area integral on the parameter manifold. Identifying
  the measure and tangent field of a [fixed slice](../roadmap/research-planning.md#fixed-time-slice)
  is part of the passage to a varifold. Curve energy variation
  [below](#curve-energy-parametric-area-and-analysis) differentiates a different functional.
- **Moving measures.** [Integral Brakke flow](../papers/GMT-stack/README.md#local-brakke-flow)
  adds time and curvature requirements. [Sudden disappearance](../test/LeanGeometryTests/BrakkePlane.lean)
  distinguishes its one-sided inequality from smooth equality. With zero curvature
  [time-independent tests](../test/LeanGeometryTests/LocalBrakke.lean#L21-L36)
  give nonincreasing integrals even at exceptional endpoints.
  The [general comparison](../roadmap/gmt-and-mcf.md#first-joint-theorem) remains open.

## Geometry in Mathlib

| Question | Pinned source and declaration | Hypotheses and tested application |
| --- | --- | --- |
| How does an ambient norm bound pass to a tangent space? | Mathlib `norm_tangentSpace_vectorSpace`. [Statement and metric](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L96-L131) | A real inner product space `F` modelled on itself, with its original inner product on each fiber. At every `x`, the norm of `v` equals the norm of its image under `NormedSpace.fromTangentSpace x`. No completeness or dimension assumption. The test transfers an arbitrary real upper bound. |
| What is the torsion of the Levi-Civita connection on two vectors? | Mathlib `CovariantDerivative.torsion_leviCivitaConnection_eq_zero`. [Construction and theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean#L355-L405) | Finite-dimensional real normed model `E`, topological chart model `H`, model with corners `I` and a C² manifold `M` with compatible C¹ RiemannianBundle metric on the tangent bundle. The entire torsion tensor field vanishes. On differentiable fields the convention is ∇ₓY − ∇ᵧX − [X,Y]. The test rewrites the tensor before evaluating at an arbitrary point and pair of vectors. |

Both [Mathlib applications and assertions](../test/LeanGeometryTests/Root.lean) use anonymous examples.

### Varifold restriction

Restricting a varifold by position to a measurable set `U` and taking its weight gives the restriction of its weight to `U`.
Apply [Mathlib's `Measure.restrict_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Restrict.lean#L329-L334)
to the first projection and reverse the equality.

```lean
import LeanGeometry.GMT.Varifold.Basic

open MeasureTheory LeanGeometry.GMT.Varifold

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {m : ℕ} (V : Measure (E × OpenGA.Grassmannian E m))
    {U : Set E} (hU : MeasurableSet U) :
    weight (V.restrict (Prod.fst ⁻¹' U)) = (weight V).restrict U :=
  (Measure.restrict_map (μ := V) measurable_fst hU).symm
```

Neither `IsOpen U` nor `OpensMeasurableSpace E` is needed here. For
[`IsOn U`](../LeanGeometry/GMT/Varifold/Basic.lean#L25-L29) check openness, zero mass on the complement and finiteness on compact subsets as well.

## Orthogonal projection onto a moving subspace

For continuity of an unoriented Gauss map, tangent plane, normal projection or least-squares residual, look for a representation of the subspace as the range of a family of continuous linear maps.

- For maps from a fixed finite-dimensional normed space into an inner product space, suppose `A` is continuous in operator norm at `x` and `A x` is injective. Then
  [`hA.starProjection_range hi`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/InnerProductSpace/RangeProjection.lean#L260-L265)
  gives continuity there of orthogonal projection onto the range.
- For varying domains see the [tangent bundle example](../roadmap/research-planning.md#fixed-time-slice).
  If the position map on a compact material manifold is injective at the chosen time, use the [`MeasurableEmbedding.exists_measurable_extend` test](../test/LeanGeometryTests/SliceRectifiability.lean#L215-L245) to extend the plane field to ambient space. The extension is continuous on the image. Its identification as the unit blow-up plane is still open.
  For the bundle argument check continuity on the total space of the finite-rank bundle and fiberwise injectivity. Continuity of the tangent planes leaves the multiplicity of the image to be determined.

In least squares, the minimum residual norm is the distance of the data to the range. Express the distance as the norm of the projection error.

```lean
import TauCeti.Analysis.InnerProductSpace.RangeProjection

example {X E V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : X → E →L[ℝ] V} {b : X → V} {x : X}
    (hA : ContinuousAt A x) (hi : Function.Injective (A x)) (hb : ContinuousAt b x) :
    ContinuousAt (fun y ↦ Metric.infDist (b y) ((A y).range : Set V)) x := by
  simp_rw [← Submodule.dist_starProjection_eq_infDist]
  exact hb.dist ((hA.starProjection_range hi).clm_apply hb)
```

At a rank drop, take `A(t)v = tv` and `b(t) = 1` on the real line. The distance is 1 at zero and 0 elsewhere.
Injectivity is sufficient only. The identically zero family also has continuous range projections.

**Redundant parameters.** If `S : W →L[ℝ] E` is surjective and `T : E →L[ℝ] V` then
`(T.comp S).range = T.range`. Given `hs : Function.Surjective S`, use
[Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Range.lean#L425-L427)
via `LinearMap.range_comp_of_range_eq_top T.toLinearMap (LinearMap.range_eq_top.mpr hs)`.
For example, when `S(u,v) = u` the second parameter cannot change the minimum residual. Rewrite `((A y).comp S).range`
as `(A y).range` to reuse the hypotheses on `A` and `b` above without injectivity of the composite.
The [material coordinate experiment](../roadmap/research-planning.md#fixed-time-slice) removes a surjective coordinate differential and a tangent space isomorphism on the two sides of the chain rule to identify the same tangent plane.

## Qin metrics and the TauCeti trivial connection

The [vendored Qin package](qin-integration.md) supplies the metric. The old `QinCompat.Geometry.Connection.Trivial` conflicted with TauCeti. For joint use with PaperLib, [`LeanGeometry.Imports.Bundles`](../LeanGeometry/Imports/Bundles.lean) now exposes TauCeti's connection and evaluation formula. Replace `CovariantDerivative.trivial I M F` by `CovariantDerivative.trivial (I := I) (M := M) F`. [History and compatibility](qin-integration.md) · [Client](../test/LeanGeometryTests/Root.lean)

| Problem and declaration | Hypotheses and conventions | Public application |
| --- | --- | --- |
| Squared length from the fiber quadratic form. `DifferentialGeometry.metric_inner_self_nonneg`. [Qin metric](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Metric/Basic.lean#L13-L45) | Real normed model `E`, topological chart model `H`, model with corners `I` and C∞ manifold `M`. `SmoothRiemannianMetric I M` is Mathlib's explicit smooth fiber metric. Its continuous symmetric bilinear form varies smoothly, is positive on nonzero vectors and has a von Neumann bounded unit sublevel set. At every `x`, `g.inner x v v ≥ 0` including `v = 0`, even in infinite dimension. [Metric structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L245-L252) | `Imports.Riemannian` exposes `DifferentialGeometry.Geometry.Metric.Basic`. Applying `Real.sq_sqrt` gives `(Real.sqrt (g.inner x v v)) ^ 2 = g.inner x v v`. [Square root lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L176-L177) |
| Evaluate the trivial connection in a direction. `CovariantDerivative.trivial_apply`. [TauCeti construction and formula](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Trivial.lean#L32-L57) | Nontrivially normed field `𝕜`, normed model `E` and fiber `F`, model with corners `I` and charted base `M`. For every section `σ : M → F` and point `x`, `∇σ(x)` and `mvfderiv I σ x` agree in `TangentSpace I x →L[𝕜] F`. Mathlib's [total derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L583-L594) makes this evaluation meaningful without extra regularity. | Rewrite by `trivial_apply` and evaluate on arbitrary `v : TangentSpace I x`. |
| Regularity of that connection at any order. `CovariantDerivative.trivial_contMDiff`. [Original Qin proof](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Geometry/Connection/Trivial.lean#L35-L56) | As above with `IsManifold I 1 M` and any `n : ℕ∞ω`. [TauCeti's instance](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Trivial.lean#L63-L75) covers real C² manifolds. | LeanGeometry adapts Qin's proof in `Imports.Bundles` at lower priority. The test uses `inferInstance` on a C¹ manifold over a general field. |

Qin takes a metric explicitly. Mathlib's Levi-Civita construction uses an instance on the tangent bundle. Match the fiber inner products and check regularity in the base point before combining results.

## Curve energy, parametric area and analysis

The root exposes the following upstream and local results through subject imports. Look up the declaration in the verification index for its full type, environment, build and axiom checks. [Riemannian](../LeanGeometry/Imports/Riemannian.lean) · [GMT](../LeanGeometry/Imports/GMT.lean) · [PDE](../LeanGeometry/Imports/PDE.lean) · [Tests](../test/LeanGeometryTests/Root.lean) · [Verification index](upstreams.json)

| Import and problem | Hypotheses and normalization | Upstream result and application |
| --- | --- | --- |
| Riemannian · TauCeti. Induced metric of an immersion. Lee, *Introduction to Riemannian Manifolds*, Ch. 2. | C¹ manifold with corners modelled on a finite-dimensional real normed space, real inner product target. For any `n : WithTop ℕ∞` assume `f` is C^(n+1) with injective `mvfderiv I f x` at every point. The induced inner product of `v,w` is ⟨df(v),df(w)⟩. | `TauCeti.inducedRiemannianMetric_inner`. Set `w=v` and apply `real_inner_self_eq_norm_sq` to obtain squared ambient speed. [Tagged source](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/Induced.lean#L48-L95) |
| Riemannian · TauCeti. First variation of curve energy. do Carmo, *Riemannian Geometry*, Ch. 9, Section 2, Prop. 2.4. | C² manifold with finite-dimensional real model and C¹ tangent metric. In 4.36.0 Mathlib infers the [C¹ tangent bundle structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean#L340-L344) from `IsManifold I 2 M`, so [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/FirstVariation/Basic.lean#L105-L106) omits a separate `ContMDiffVectorBundle` instance. For real `a,b` a [fixed endpoint variation](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/MFDeriv/Variation.lean#L63-L73) is C² at each `(0,t)` with `t ∈ uIcc a b` and fixes each endpoint near parameter zero. [Energy](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/Energy.lean#L63-L68) uses the oriented integral ½∫ₐᵇ‖γ′‖². | `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy`. Apply `.deriv` to obtain −∫ₐᵇ⟨V,Dₜγ′⟩ at the central curve, with variation field V and acceleration for the metric's Levi-Civita connection. [First variation](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/FirstVariation/Basic.lean#L289-L300) |
| GMT · OpenGA. Parametric area and varifold mass. Simon, *Introduction to Geometric Measure Theory*, Chs. 2, 8. | A C¹ map `f : EuclideanSpace ℝ (Fin 2) → E` into a real inner product space has finite area on compact K. The varifold construction further assumes finite-dimensional Borel E and a measurable plane lift P agreeing with the differential image where the area Jacobian is nonzero. Mass integrates `(fderiv ℝ f x).toLinearMap.normDet` over the parameter domain with multiplicity. | `OpenGA.Varifold.finite_area_of_isCompact hf hK` supplies finite area. Rewrite mass by `OpenGA.Varifold.mass_ofParametrization` and apply finiteness again. Passing to Hausdorff measure on a general image still needs the area formula. [Construction and results](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/GeometricMeasureTheory/Varifold/Parametrization.lean#L33-L106) |
| GMT · [Local proof](../LeanGeometry/Analysis/PDE/BrunnMinkowski.lean) of the EllipticRegularityLean statement. Volume of Minkowski sums. Armstrong, Kuusi and Loher, *Elliptic Regularity*, manuscript p. 7, Thm 1.3, (1.5). | Positive integer d and nonempty compact `A,B ⊂ PDE.Vec d` with coordinates `Fin d → ℝ` and product Lebesgue measure. Values in ℝ≥0∞, real exponent 1/d. Neither convexity nor positive volume required. | `PDE.brunn_minkowski` yields vol(A)^(1/d) + vol(B)^(1/d) ≤ vol(A+B)^(1/d). Taking B=A gives vol(A+A)^(1/d) ≥ 2·vol(A)^(1/d) for the pointwise sum. [Statement](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/Ch1Statements/BrunnMinkowski.lean#L12-L16) · [Manuscript](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/manuscript/ellipticregularity.pdf) |
| PDE · [Local proof](../LeanGeometry/Analysis/PDE/GaussianPoincare.lean) of the EllipticRegularityLean statement. Gaussian Poincaré inequality. Armstrong, Kuusi and Loher, *Elliptic Regularity*, p. 22, Prop. 1.21. | Positive integer d, t>0 and smooth compactly supported real u on `PDE.Vec d`. Use product Lebesgue measure, Φₜ(x)=(4πt)^(−d/2)exp(−Σxᵢ²/(4t)) and the Euclidean norm of the coordinate gradient. The full bound is ∫u²Φₜ−(∫uΦₜ)² ≤ 2t∫‖∇u‖²Φₜ. | `PDE.GaussianPoincare.gaussian_poincare_full`. The test applies the variance estimate and uses an extra zero Gaussian mean assumption to cancel the squared mean, giving a weighted L² bound. Huisken's evolving area measure requires a separate geometric argument. [Original declaration](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Final.lean#L80-L92) · [Manuscript](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/manuscript/ellipticregularity.pdf) |

## Joint imports with PaperLib

For the [local selection](../external/paperlib/UPSTREAM.md) of [PaperLib in `FormalPapers`](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib) import the required modules explicitly alongside `import LeanGeometry`. The [joint test](../test/LeanGeometryTests/PaperLibSmoke.lean) imports seven modules and applies ten declarations covering the projection Grassmannian, varifold weight and monotonicity, Gaussian area of a plane, Brakke flow, shrinking spheres, unweighted volume variation and symmetry of the second fundamental form.

The test checks transitive axioms for all ten and the three connection declarations above, allowing only `propext`, `Classical.choice` and `Quot.sound`. The Brakke density ratio limit assumes monotonicity. See the [integration audit](paperlib-integration.md) for hypotheses, sources and differences from the local interfaces.

## Q-valued functions

Import [`LeanGeometry.GMT.QValued`](../LeanGeometry/GMT/QValued.lean) and look in `LeanGeometry.QValued`. The source is ℝᵐ. For the standard examples below take m, n and Q positive. Configurations consist of Q points in ℝⁿ counted with multiplicity, with minimum ℓ² matching distance. [Applications to a common minimizer](../test/LeanGeometryTests/QValuedIntegration.lean) · [Paper index](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)

| Goal | Public declaration | Hypotheses and conclusion |
| --- | --- | --- |
| 1.7 · Lipschitz extension | [`dls_theorem_1_7`](../LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean#L88) | For Q > 0 a K-Lipschitz map on any subset extends to ℝᵐ with constant at most C(m,Q)K, independent of n. For nonempty data the same extension preserves every closed-ball bound centered at a Q-fold single point. |
| 0.8 · Minimizer with prescribed trace | [`dls_theorem_0_8`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88), [`dls_dirichlet_of_trace`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L102) | On a bounded [Lipschitz domain](../LeanGeometry/GMT/QValued/DLSTraceChartGeometry.lean#L31) prescribe W¹,² data or a boundary trace admitting such an extension. Compare energies against all competitors with the same trace, equality understood almost everywhere for codimension-one Hausdorff measure on the boundary. |
| 0.9 and 3.9 · Interior Hölder regularity | [`dls_theorem_0_9`](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L124), [`dls_theorem_3_9`](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L108) | The exponent α(m,Q) is chosen before the target dimension n. A minimizer has a [continuous representative](../LeanGeometry/GMT/QValued/DLSEnergyDecayInterior.lean#L65) with Hölder estimates on each interior compact set. For m = 2, α = 1/Q, including Lipschitz continuity for Q = 1. |
| 0.11 and 0.12 · Singular set | [`dls_theorem_0_11_all`](../LeanGeometry/GMT/QValued/DLSSingularAll.lean#L17), [`dls_theorem_0_12`](../LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean#L86) | Near a [regular point](../LeanGeometry/GMT/QValued/DLSRegularity.lean#L26-L35) analytic branches recover the map almost everywhere, each pair identical or everywhere distinct. The singular set is relatively closed, of Hausdorff dimension at most m−2 for m ≥ 3, countable and locally finite in the plane. |
| 5.1 · Planar homogeneous classification | [`dls_proposition_5_1`](../LeanGeometry/GMT/QValued/DLSPairConformal.lean#L107), [a.e. version](../LeanGeometry/GMT/QValued/DLSBranchRepresentative.lean#L56) | Continuous nontrivial minimizers on the unit disk with zero barycenter and positive degree of homogeneity have a [monomial decomposition of rational degree](../LeanGeometry/GMT/QValued/DLSBranchClassification.lean#L47-L62). The real linear coefficients of nonzero branches are injective. With a.e. hypotheses the expansion describes the continuous essential representative. |
| 5.2 · Planar convergence rate | [`dls_proposition_5_2_corrected`](../LeanGeometry/GMT/QValued/DLSRateZero.lean#L172), [translated identity counterexample](../LeanGeometry/GMT/QValued/DLSRateCounterexample.lean#L64) | For a continuous positive-energy minimizer on the disk, use the trace representative on the outer circle. [Frequency, normalized height and energy](../LeanGeometry/GMT/QValued/DLSRateAsymptotics.lean#L39-L42) have power error bounds. In the project's correction the normalized energy limit D₀ is positive exactly when the center value is the Q-fold origin. |
| 5.3 · Planar tangent map uniqueness | [`dls_theorem_5_3_of_energy`](../LeanGeometry/GMT/QValued/DLSRateTangent.lean#L103) | A continuous minimizer on the disk with positive energy and center value the Q-fold origin has normalized blow-ups converging uniformly on every compact subset to a unique homogeneous tangent map as the radius decreases to zero. |

The [47-item checklist](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md) distinguishes scope in the [original paper](https://arxiv.org/abs/0803.0060v4), [authors' errata](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf) and project corrections. For example, on a bounded Lipschitz domain the W¹,² fixed-trace class in Proposition 2.10 is closed under DLS weak W¹,ᵖ convergence for [p ≥ 2](../LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean#L53) but closure fails at [p = 4/3](../LeanGeometry/GMT/QValued/DLSMixedTrace.lean#L288). There the limit retains its W¹,ᵖ trace but falls outside W¹,². Sphere and cube boundaries use specified angular parametrizations, manifold estimates use local frames, and equivalence with independent atlas definitions remains unchecked. Human review and author confirmation of the literature correspondence remain outstanding.

## Huisken monotonicity formula and rescaling

Huisken, JDG 31 (1990), pp. 288–289. Project maintainer Hong-Rui (formerly Huang) confirmed the frozen scope of three local proofs in `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow`. Use `gaussianArea_derivative` for ordinary velocity −Hν (Theorem 3.1), `rescaledArea_derivative` for equation (4) (Corollary 3.2) and `rescaledArea_derivative_of_ordinary` after rescaling an ordinary flow by (3). H is the trace. Area uses the material immersion's induced measure, counting material multiplicity at self-intersections. TauCeti curve energy, OpenGA parametric area and Scott volume inequalities each use different objects. No equivalence with these was added. [Frozen statements and quantifiers](../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87-L156) · [Statement and axiom review](research-progress.md#frozen-statements-for-huiskens-monotonicity-formulas-31-and-32) · [Merge](https://github.com/FilSid/LeanGeometry/pull/3)

## Dependencies of the first examples

| Local result | Upstream application and scope |
| --- | --- |
| `LeanGeometry.undoUnitHorizontalTranslation` | `Int.pred_succ` gives `a.succ.pred = a` for every integer `a`. Apply it to the first coordinate of a pair. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Init.lean#L43) · [Application](../LeanGeometry/Smoke.lean) |
| `LeanGeometry.dist_le_two_mul_of_mem_closedBall` | In any pseudometric space `dist_triangle_right x y c` bounds distance by the sum of distances to the center. `Metric.mem_closedBall` expands to `dist point center ≤ r` for any real radius. `add_le_add` uses monotonicity on both sides in a preorder and `two_mul` gives `2 * r = r + r` in a nonassociative semiring, here both over the reals. [Triangle inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L218-L219) · [Closed ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L419-L423) · [Application](../LeanGeometry/ClosedBall.lean) |

## Mathematical conventions

These conventions are local to the cited results. In particular, compare
the metric and the choice of normal before changing signs or units.

- **Signed hypersurfaces.** In [`chartLaplacian_position`](../LeanGeometry/Huisken1990/ChartDivergence.lean#L268-L278)
  the divergence-form Laplace–Beltrami operator satisfies $\Delta_g F=-H\nu$,
  with scalar $H$ the tangential trace of $D\nu$. Reversing the unit normal
  changes both scalar and normal signs. The [vector formulation](../LeanGeometry/MeanCurvatureFlow/Basic.lean)
  prescribes only normal velocity, whereas [PaperLib's parametrized flow](paperlib-integration.md#seven-native-modules-and-their-mathematical-scope)
  prescribes full velocity.
- **Trace versus average.** For the *same* diagonal terms of the second
  fundamental form in the *same* orthonormal frame,
  $H_{\mathrm{tr}}=mH_{\mathrm{avg}}$. Both vanish for the empty frame.
  [`immersionMeanCurvature_eq_smul_average`](../LeanGeometry/Bridges/Immersion/MeanCurvature.lean#L34-L42)
  does not compare different definitions of the second fundamental form.
- **Kähler–Ricci flow.** In the [Tosatti–KAWA calculation](../LeanGeometry/Geometry/Kahler/FirstChern.lean#L31-L64),
  `ricciForm_apply` takes the negative `localDDC` of the log metric determinant.
  In the project's real $(1,1)$ quotient, $[\mathrm{Ric}(\omega)]=2\pi c_1$.
  This identifies the factor in the [class evolution](../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L57-L59),
  without identifying this model with every definition of a Chern class.
- **Density.** The [local ratio](../LeanGeometry/GMT/Density/Basic.lean)
  uses open balls, $\mu(B_r(x))/(\omega_m r^m)$, and extended nonnegative
  values as $r\downarrow0$. A [unit tangent](../LeanGeometry/GMT/Rectifiable/Density.lean)
  gives the same limit with closed balls. Sphere mass need not vanish at
  a given radius. The [unit tangent calculation](../papers/GMT-stack/README.md#unit-tangent-transfer)
  uses Mathlib's [`μHE[m]`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Measure.lean#L62-L83),
  scaled to agree with Euclidean volume on planes. We do not claim a
  separate Lean proof of the explicit covering constant below.
- **Plane models.** [OpenGA planes and PaperLib projections](../LeanGeometry/Bridges/Varifold/Basic.lean)
  encode the plane component differently. In positive dimension,
  [unit blow-up implies the cone test](../LeanGeometry/Bridges/Rectifiable/Cone.lean).
  The [half-plane edge](../LeanGeometry/GMT/Rectifiable/HalfPlane.lean)
  has density one half and passes the cone test without a unit blow-up.
  See [first variation](#varifold-first-variation) for the singular part.

### Comparing sources

- **Induced metric and mean curvature.** For an immersion `f` use the pullback `gₓ(u,v) = h_{f x}(dfₓ u, dfₓ v)` in the classical calculation. The candidate TauCeti construction allows separate metrics and a target connection. Its `immersionMeanCurvatureVector_eq_sum` averages the diagonal values of the normal second fundamental form in an orthonormal source frame and gives zero in dimension zero. Classical Riemannian immersions also require the target Levi-Civita connection. Compare OpenGA's `OpenGA.Surface.inducedMetric_inner`. [TauCeti definition and statement](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Geometry/Manifold/Riemannian/Immersion/MeanCurvature.lean#L319-L342) · [OpenGA source](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/Riemannian/Surface/InducedMetric.lean)
- **Smooth MCF velocity.** GMT-stack uses the trace vector. For a sphere of radius `R` and dimension `m` with outward unit normal `ν`, scalar `H=m/R` and normal velocity `−Hν`. To compare with the average, first align normal projections, second fundamental form signs and induced metrics, then multiply by `m` in positive dimension. No general cross-library equality is implied. [GMT-stack smooth flow](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mean-curvature-flow.tex#L3-L28)
- **Euclidean distance and area.** `EuclideanSpace ℝ (Fin n)` uses ℓ². The product instance on `Fin n → ℝ` uses the sup norm. Check the distances used for diameters and Jacobians. For positive integer `m`, Mathlib's `MeasureTheory.Measure.hausdorffMeasure` uses covering cost `diam^m`. GMT-stack follows Simon, Ch. 1, Section 2, with `ωₘ(diam/2)^m`, a factor of `ωₘ/2^m` for the same distance, where `ωₘ` is Euclidean unit ball volume. Dimension zero uses counting measure. [Mathlib model](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L107-L114) · [Mathlib measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L535-L551) · [GMT-stack measure](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/measures.tex#L52-L64)
- **Multiplicity and first variation.** In GMT-stack (`1 ≤ m < n`), rectifiable varifolds on open Euclidean `U` have weight `θ ℋᵐ↾M` on an ℋᵐ-measurable countably m-rectifiable `M ⊂ U` with locally finite restricted measure in U and positive measurable locally integrable `θ`. Integral varifolds require integer multiplicity a.e. OpenGA parametric area counts multiplicity. Identifying image measure needs the area formula. TauCeti's surveyed `Euclidean.firstVariation_apply` uses measures finite on compact sets and compactly supported C¹ fields, giving `δV(X)=∫tr(P∘DX)dV` without imposing rectifiability or integrality. In the literature, with generalized curvature and no singular part, `δV(X)=−∫H·X d‖V‖`. [GMT-stack first variation, Simon Ch. 8](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L5-L33) · [TauCeti source](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/Basic.lean#L292-L306)

## Sources for further questions

These specific targets have yet to pass public import tests. Other results from the same libraries appear above.

| Goal | Next pinned source | Verification status |
| --- | --- | --- |
| Characteristic classes | TauCeti `firstChernClass_trivial` gives vanishing first Chern class for a trivial complex bundle. [Statement](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Topology/VectorBundle/Orientation/Complex/FirstChernClass.lean#L237-L242) | The path was missing from the then selected tag `v4.35.0+patch1`. |
| Elliptic estimates and mass of currents | Scott's `PDE.almgren_monotonicity` uses explicit Euclidean balls. `AFree.absolutelyContinuous_of_isAKMass` concerns absolute continuity of mass for top-dimensional metric currents. [Harmonic frequency](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/Ch2Statements/AlmgrenMonotonicity.lean) · [Mass measure](https://github.com/scottnarmstrong/A-free-measures/blob/353dcb64de5c35eee96d73c6d752e0e1b34cfaa5/AFreeStatements/MetricCurrentAC.lean) | Almgren imports failed on the 4.35.0 baseline. A-free-measures was located in source only. EllipticRegularityLean supplies the volume and Gaussian estimates above. |
| Curvature, geodesics, comparison | Search pinned Mathlib for the source's curvature sign, geodesic parameters and global assumptions, then the matching Qin revision. | Choose a concrete theorem first. |
