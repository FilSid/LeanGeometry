# GMT-stack

See the [P9 research sequence](../../roadmap/gmt-and-mcf.md#p9-research-sequence)
for the planned comparison of smooth MCF with integral Brakke flow.

## Local GMT

The following comparisons use GMT-stack revision `6d830a85434f518f8bd2530f71eeeea850a550eb`.
Use the [topic index](../../docs/knowledge-map.md#topic-and-source-index)
for narrow imports. Names below are relative to `LeanGeometry`.

- [Rectifiability and tangents](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/rectifiability.tex#L24-L35).
  [`GMT.HasFlatTangentAt`](../../LeanGeometry/GMT/Rectifiable/TangentPlane.lean)
  tests all positive scales tending to zero against continuous compactly
  supported functions. It requires finite mass in a neighborhood of the
  point and a positive finite limiting multiplicity. The plane and
  multiplicity are unique. `GMT.HasUnitTangentAt` specializes to normalized
  Hausdorff measure on a set and multiplicity one. It gives density one
  for both [open and closed balls](../../LeanGeometry/GMT/Rectifiable/Density.lean).
  Our [pointwise transfer lemma](../../LeanGeometry/GMT/Rectifiable/TangentTransfer.lean)
  preserves this unit limit under Borel enlargement with added area $o(r^m)$
  in open balls. It works in dimension zero and only requires finite area
  in one neighbourhood of the centre. Neither set needs to contain the centre.
  The [chart application](../../test/LeanGeometryTests/TangentTransfer.lean)
  uses a locally finite carrier. Existence on the pieces and the source's
  full almost-everywhere result for Hausdorff-measurable sets remain
  [open](../../roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem).
  In positive dimension it implies [PaperLib's cone criterion](../../LeanGeometry/Bridges/Rectifiable/Cone.lean).
  This uses closed balls and a strict exterior inequality. The
  [general Radon measure statement](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/rectifiable-cone-characterization.tex#L64-L77)
  uses open balls and a non-strict inequality. The [client](../../test/LeanGeometryTests/TangentConeCompat.lean)
  handles dimension zero separately by local counting, since the strict
  inequality excludes the apex. At the [edge of a half-plane](../../LeanGeometry/GMT/Rectifiable/HalfPlane.lean)
  PaperLib's criterion holds with density one half, yet no positive finite
  multiplicity gives a flat tangent there.
  [`Compat.isCountablySurfaceRectifiable_iff`](../../LeanGeometry/Bridges/Rectifiable/Surface.lean)
  compares two-dimensional Lipschitz covers with Tau Ceti in any Borel
  normed additive commutative group. The change of parameter norm is
  bi-Lipschitz. Each patch can keep its image on the corresponding domain.
  Existence of tangents is a separate question.
- [Varifolds and first variation](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L4-L34).
  In a finite-dimensional real inner product space with Borel sets,
  [`GMT.Varifold.IsOn`](../../LeanGeometry/GMT/Varifold/Basic.lean) uses a
  joint measure on positions and OpenGA planes. Its weight vanishes off
  the open domain and is finite on compact subsets inside it.
  [`RepresentsOn`](../../LeanGeometry/GMT/Varifold/Integral.lean) uses a
  Borel, countably rectifiable carrier of locally finite area, positive
  multiplicity extended by zero and a measurable plane field on the
  ambient space. The unit tangent condition refers to the carrier almost
  everywhere, independently of the density. Integrality asks for integer
  multiplicity almost everywhere on that carrier. Changing the plane label
  on a set of positive weight can preserve mass while invalidating the
  tangent condition. In positive dimension the [PaperLib conversion](../../LeanGeometry/Bridges/Varifold/Integral.lean)
  keeps the same carrier and multiplicity and sends planes to projections.
  Zero mass outside the open set still allows boundary points in the support.
- [`GMT.Varifold.HasFirstVariationDecompositionOn`](../../LeanGeometry/GMT/Varifold/FirstVariation.lean)
  uses the sign convention $\delta V=-H\thinspace \Vert V\Vert+\nu\thinspace \sigma$ with
  positive singular variation $\sigma$ and a $\sigma$-almost everywhere
  unit field $\nu$. This implies local boundedness. Existence of the
  decomposition from local boundedness is open. Setting $\sigma=0$
  recovers the full curvature identity. Normality is independent of this
  specialization. The [projection map](../../LeanGeometry/Bridges/Varifold/Basic.lean)
  retains the joint measure. Two [atoms over one position](../../test/LeanGeometryTests/VarifoldVariation.lean)
  with different planes have identical spatial weights. For measurable
  opens, [stationarity](../../LeanGeometry/Bridges/Varifold/Stationary.lean)
  transfers in both directions on the image and [orthogonal curvature](../../LeanGeometry/Bridges/Varifold/FirstVariation.lean)
  transfers to PaperLib. The Borel-space density results use PaperLib's
  mass ratio theorem without requiring integral multiplicity.

### Unit tangent transfer

A small chart can determine the tangent of a much larger set. Let
$N\subseteq M$ be Borel subsets of a finite-dimensional real Euclidean
space. Write $\mathcal H^m$ for Euclidean Hausdorff measure and take open
balls. Suppose $M$ has finite area in **one neighborhood** of $x$ and

$$
\mathcal H^m((M\setminus N)\cap B_r(x))=o(r^m)
\quad\text{as }r\downarrow0.
$$

If $N$ has unit tangent $P$ at $x$, so does $M$. Here a unit tangent
means convergence to area on $P$ with multiplicity one, tested at **all**
positive scales approaching zero. Neither set need contain $x$.
Import [`LeanGeometry.GMT.Rectifiable.TangentTransfer`](../../LeanGeometry/GMT/Rectifiable/TangentTransfer.lean)
and use `LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff`.

**Why it works.** Take a continuous test function $\varphi$ supported
in $B_R(0)$ with $R\gt0$. Only points of $B_{Rr}(x)$ contribute after
rescaling. Local finiteness makes subtraction of the two integrals valid
at small scales. The absolute difference of the rescaled integrals is at most

$$
\lVert\varphi\rVert_\infty R^m
\frac{\mathcal H^m((M\setminus N)\cap B_{Rr}(x))}{(Rr)^m}.
$$

The fraction tends to zero, so every test has the same limit. For $m=0$
this uses counting measure. An [isolated point and a distant ray](../../test/LeanGeometryTests/TangentTransfer.lean#L55-L69)
show why finiteness away from the point is unnecessary.

**Why a bounded ratio fails.** Add the imaginary axis to the real axis.
At zero the added length is exactly $2r$, hence $O(r)$, yet the density
doubles. A unit tangent in *any* direction would force density one.
See [`crossing_lines` and `axes`](../../test/LeanGeometryTests/TangentTransfer.lean#L119).

For a locally finite carrier, [`ae_transfer_on_piece`](../../test/LeanGeometryTests/TangentTransfer.lean#L88-L117)
bounds the omitted open-ball mass by Tau Ceti's closed-ball estimate
at almost every point of the piece. This transfers **existing** tangents.
[Proving existence on the pieces](../../roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem)
is a separate step.

## Local Brakke flow

[Definition 14.6.1, tag E7CE50A27004](https://aosunmath.github.io/GMT-stack/tag/E7CE50A27004/)
and the [source at the same revision](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex#L4-L37)
guide [`MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn`](../../LeanGeometry/MeanCurvatureFlow/Brakke/Basic.lean).
The dimension is positive and the ambient dimension is one higher.
The family retains every time slice on an interval, with zero mass outside
the open spatial domain. Each compact time interval has a uniform mass
bound on every interior compact set and finite local curvature energy.
Only almost every time must admit an integral varifold with the full
first variation identity and normal curvature.

The Lean formulation uses weak measurability for scalar tests with respect
to completed Lebesgue measure on the interval, a jointly Borel curvature
representative and explicit integrability of endpoint and iterated
integrals. Test functions are ambient representatives that are C¹ near
each point of the slab, nonnegative on the slab and supported there in
a common interior compact spatial set. These choices specify the working
formulation. Equivalence with other regularity conventions remains open.

[`Compat.toPaperLib_brakke`](../../LeanGeometry/Bridges/Brakke/PaperLib.lean)
specializes the domain to the whole space. It uses
[PaperLib's weight formulation](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/BrakkeFlow/IntegralBrakkeFlow.lean#L643-L655)
through the locked dependency. Projection transport preserves first
variation and the weight. Uniform mass and energy bounds give the
time-integrated bound. Every global test restricts to an admissible slab
test. The theorem gives one direction only. Extension across an arbitrary
spatial boundary can add a singular term.

[`stationary_flow`](../../LeanGeometry/MeanCurvatureFlow/Brakke/Stationary.lean)
uses a stationary integral varifold on the whole space.
[`IsIntegralBrakkeFlowOn.drop`](../../LeanGeometry/MeanCurvatureFlow/Brakke/MassDrop.lean)
sets any local flow to zero at and after a chosen time. If $a\lt b$ and $[a,b]$ lies in the time domain,
[`no_creation`](../../LeanGeometry/MeanCurvatureFlow/Brakke/MassDrop.lean#L97-L100)
shows that when all weights vanish on $[a,b)$, no admissible test detects
positive mass at $b$. Together these verify [disappearance, tag DE579F937CAC](https://aosunmath.github.io/GMT-stack/tag/DE579F937CAC/)
and [exclude creation](../../LeanGeometry/MeanCurvatureFlow/Brakke/Examples/Plane.lean)
for a unit linear hyperplane.

The [multiplicity client](../../test/LeanGeometryTests/BrakkeMultiplicity.lean)
also checks disappearance for every positive integer weight on a linear
hyperplane, on any time interval. For a linear hyperplane $P$ and a finite
constant $c\gt 0$, the constant family $c\thinspace \mathcal H^m\restriction P$
on $[a,b]$ with $a\lt b$ satisfies the whole-space LeanGeometry definition
exactly when $c$ is an integer. Restricting the weight identity to $P$
forces the same multiplicity almost everywhere, even for another lift.
Yet half that plane's unit mass at $a$ followed immediately by zero is
admissible in both formulations. More generally, any measure finite on
compact sets may occur at the initial time of such a flow on $[a,\infty)$.
This freedom at the initial time does not extend to creating mass at $b$.

Translated affine planes and [Proposition 14.6.2](https://aosunmath.github.io/GMT-stack/tag/8F7B94661BFD/)
remain open. Follow the [smooth-to-Brakke roadmap](../../roadmap/gmt-and-mcf.md#first-joint-theorem)
for the proposed proof steps and the next test on a smooth time slice.
The [disappearing plane reader](../../examples/proof-view/README.md)
compares the argument by intervals with the implementation via mass drop.

## Gaussian density at an endpoint

Source: [Corollary 14.4.4, tag EDEB2CF33691](https://aosunmath.github.io/GMT-stack/tag/EDEB2CF33691/), [Huisken monotonicity, Theorem 14.4.3](https://aosunmath.github.io/GMT-stack/tag/09F92AB39467/), and [smooth mean curvature flow, Definition 14.1.1](https://aosunmath.github.io/GMT-stack/tag/3FFB3EED5409/). The source repository's HEAD checked on 2026-12-05 was `6d830a85434f518f8bd2530f71eeeea850a550eb`: [flow definition](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mean-curvature-flow.tex#L4-L10), [kernel, monotonicity and density](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mcf-monotonicity.tex#L16-L64).

The source-facing half-open API is `LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow`: `exists_gaussianDensity` gives the finite nonnegative left limit of the Gaussian integral, `exists_gaussianDensity_radius` gives its radius version, and `gaussianRatio_monotoneOn` covers the entire range `0 < r ≤ √(t₀-a)`. `gaussianRatio_le_initialArea` explicitly compares every available ratio with the actual initial-slice integral. All work for every spatial center, with the original immersion's moving induced area; no terminal smoothness, global normal, normal parametrization, nonempty material manifold, monotonicity assumption or integral-identity assumption is required. `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.radius_limit_iff` proves both directions of the parameter-limit equivalence.

`GeneralSmoothFlow` describes a smooth family of immersions. In every regular material chart, the normal projection of the actual time velocity is the induced trace mean curvature vector; a tangential component is allowed. The chart's smooth inverse is part of the definition of a regular chart, not an extra flow equation. [ChartCurvature](../../LeanGeometry/GMT/MeanCurvatureFlow/ChartCurvature.lean) proves the relevant coordinate trace and its regular reparametrization/overlap invariance in arbitrary dimension. The proof computes the Gram-induced area in finitely many charts, differentiates it for the actual material velocity, cancels the Gaussian flux by closed first variation, and proves the derivative nonpositive.

For the half-open theorems, `n` is the hypersurface dimension and `P` is the smooth material manifold, with topology, chart, smoothness and Borel instances for the manifold and its integral. `CompactSpace P` and `T2Space P` express the closed-manifold convention; `A : GeneralInitialFlow n P a t₀` is the half-open flow, `y` is arbitrary, and `a < t₀` supplies a nonempty earlier time interval. The density conclusion is `∃ L : ℝ, 0 ≤ L ∧ Tendsto … (𝓝[<] t₀) (𝓝 L)`; the terminal slice need not exist. The flow is represented by a total Lean function whose values outside `[a,t₀)` are unconstrained. A separate construction from a subtype-valued half-open source object to that total function is not provided.

`GeneralInitialFlow` restricts the actual smooth MCF equation to `(a,t₀)`, requires the initial actual slice to be an immersion, and requires the position and the chartwise spatial differential to be jointly continuous within `[a,t₀)`. These are one-sided first-order geometric regularity conditions, not an assumption about the Gaussian integral. `GeneralInitialFlow.of_contMDiffOn` constructs the interface from an interior `GeneralSmoothFlow`, the ordinary `ContMDiffOn` condition on the actual half-open spacetime domain and the initial immersion. No value, smoothness, or MCF equation to the left of `a` is required. `tendsto_gaussianArea_initial` derives the actual Gaussian integral's right continuity using the initial Gram measure and the proven area-ratio change of measure.

The Gaussian is `(4π(t₀-t))^(-n/2) exp(-‖x-y‖²/(4(t₀-t)))`. Induced area is the repository's chartwise Gram measure on the material manifold, so immersed sheets count with material multiplicity. It is characterized on each chart of the chosen cover; no new equality between different cover constructions or with a Hausdorff measure on the image is asserted. The vector curvature is the normal projection of the inverse-Gram Hessian trace, matching the Euclidean coordinate formula for the source's trace of the second fundamental form; a bridge to a separate native connection-based definition is not part of this result.

For `a < t₀`, `r = √(t₀-t)` and `t = t₀-r²` are mutually inverse for `a ≤ t < t₀` and `0 < r ≤ √(t₀-a)`. Squaring reverses time order: `0 < r₁ ≤ r₂` implies `t₀-r₂² ≤ t₀-r₁²`. As `r ↓ 0`, `r² → 0`, and conversely `√(t₀-t) → 0` as `t ↑ t₀`; the limits therefore coincide. For `GeneralInitialFlow`, the maximal radius is included, and its actual slice is `a`: the proof first derives right-continuity of the true induced Gaussian integral at `a`, then extends interior time monotonicity to `a`. The existing `GeneralSmoothFlow.gaussianRatio_monotoneOn` and the signed `Huisken1990.SmoothHypersurfaceFlow.gaussianRatio_monotoneOn` remain unchanged: their `Ico a t₀ ⊆ U` premise for an open `U` requires an actual smooth MCF on the left of `a`. They are useful open-domain variants, not the new half-open endpoint interface.

The previous `Huisken1990.SmoothHypersurfaceFlow` API also has a centered derivative and density result. The signed model fixes a global normal and prescribes the full velocity $kF-H\nu$. In the ordinary case $k=0$ used for density this forces normal motion. In the rescaled case $k=1$ the position term may have a tangential component.
