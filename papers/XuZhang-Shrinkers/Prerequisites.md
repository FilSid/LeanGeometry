# Prerequisites for the smooth Xu–Zhang conclusions

[Source expectations](Expectations.md) · [Current proof obligations](Roadmap.md)

The [independent source record](PrerequisiteExpectation.md) and
[review through 5fb0aaf5](PrerequisiteReview.md) cover the three inputs
and the limits of eight supporting modules. These are the supplied PDF versions. Line numbers for Xu–Zhang refer
to the supplied TeX. This is scope selection for supporting mathematics.
A projection, a sign estimate or a topological conclusion used below
must itself be proved from the source hypotheses before acceptance.

The author has requested the actual Sun–Zhang results at their two
uses in Xu–Zhang. The two analytic substitutions below are preserved
for comparison only. See [the reopened task](Roadmap.md#current-task).

## Inputs used at 96f3c171

The three source assessments below record the initial plan. The
[reconciled comparison](Review.md#joint-review-at-96f3c171) and
[reuse decisions](#reuse-decisions-for-the-resumed-proof) describe
the current application. The following results can be used separately.

| External result and role | Lean proof for the application | Scope |
| --- | --- | --- |
| Sun–Zhang 3.1, fibration | [Homogeneous holomorphic family](../../LeanGeometry/Bridges/Kahler/ShrinkerAnalyticFibration.lean) | Ric ≥ 0. The construction uses a whole-space estimate and auxiliary parallel fields. All values are regular. The subsequent [family theorem](../../LeanGeometry/Bridges/Kahler/ShrinkerFamilyProduct.lean) does not use those fields. |
| Sun–Zhang 3.10, topology | [Simple connectivity](../../LeanGeometry/Bridges/Kahler/ShrinkerSimplyConnected.lean) | Ric ≥ 0. The proof uses a compact obstruction to a free action on the central slice of a product on the cover. |
| Berndtsson 1.2, curvature | [Direct image](../../LeanGeometry/Bridges/Kahler/DirectImageBundle.lean) and [fiberwise norm](../../LeanGeometry/Bridges/Kahler/DirectImageBundleMetric.lean) | All base directions for the anticanonical line in a locally holomorphically trivial family of compact connected Kähler manifolds. No assertion about varying complex structures or higher rank. |
| Li–Zhang 4.4, rescaled differential estimate | [Bound on compact sets](../../LeanGeometry/Bridges/Kahler/ShrinkerHomogeneousBound.lean) | A finite tuple of holomorphic functions with arbitrary real weights. The rescaled metric dominates a positive multiple of the pulled-back coordinate metric on each compact set, uniformly for all nonnegative times. |

## Sun–Zhang

Song Sun and Junsheng Zhang, arXiv:2410.09661v2, 9 March 2025,
Theorem 3.1 and Proposition 3.10. PDF SHA256
`9c1819291ef306dd40064316e616e7fe02cc0aa40d1a7b34b384b7947ecef069`.

**Full result.** Theorem 3.1 produces a polarized Fano fibration for
every complete Kähler–Ricci shrinker, without a Ricci sign assumption,
including quasi-projectivity of X. The proof in §3 uses properness,
the isometric torus, rational approximation of its moment map, Kähler
reduction and log pairs. Compactness of the critical set in Proposition
3.5 uses birational changes across critical levels and boundedness of
Fano-type varieties. The subsequent construction uses base point
freeness, extension of the homogeneous map, Hörmander sections, an
equivariant projective embedding and Stein factorization. The full
algebraic conclusion entails several substantial separate developments
even once one has a proper holomorphic projection.

**Earlier analytic scope, superseded.** Xu–Zhang lines 261–305 and 595–620 use the analytic
consequences. Seek a proper finite tuple of homogeneous holomorphic
functions on a nonnegatively Ricci curved shrinker. Its image needs
regular charts off a negligible set and compact connected regular
fibers. Prove the needed nullity on the total space as well. The
analytic projection itself is a major open construction. If this
requires the reduction or boundedness argument above, it stays on
the critical path. At the interface, real weights of either sign
suffice to descend a flow through separating coordinates. The diagonal
linear maps provide ambient holomorphic extensions at singular points.
For the limit potential, compact connected regular fibers should
suffice locally. This can dispense with the present universal analytic
descent condition and compact chains through every singular fiber.
Use a point base for the compact case.

**Topology.** At line 779 Xu–Zhang use Proposition 3.10 separately.
Its proof uses finiteness of the fundamental group, lifting the circle
action, connected levels, and simple connectivity of a klt weak Fano
quotient. Either prove simple connectivity or prove triviality of the
global twisting in a direct product construction. A local product or
a splitting of a universal cover leaves the original target open.

## Berndtsson

Bo Berndtsson, *Curvature of vector bundles associated to holomorphic
fibrations*, Annals of Mathematics 169 (2009), 531–560, Theorem 1.2,
§§4–5 and appendix. PDF SHA256
`0c09ba296494ee461ebb10beb6e1cb1eb248cd4dd680acbf8da16cc572eff55a`.

**Full result.** A proper holomorphic submersion with Kähler total
space and a (semi)positive Hermitian line bundle L gives Nakano
(semi)positivity of the L² direct image of the relative canonical
bundle twisted by L. Its full proof requires extension of sections,
holomorphic frames, Chern curvature for arbitrary rank, primitive
form corrections and a simultaneous estimate for several sections
and base directions. Even the anticanonical line case over arbitrary
base directions can involve deformation of complex structure and a
nontrivial correction for the lift.

**First scope.** Xu–Zhang Lemma 3.2 is used at line 620 for a
holomorphically lifted orbit. Pull back to a fixed compact connected
fiber. Keep the weighted complex variance inequality for arbitrary
smooth weights and complex observables, and the scalar mass variation
for general finite measures. This also applies to locally trivial
families with a holomorphic lift. It avoids the independent general
bundle and deformation theories. The remaining cost includes weak
elliptic regularity, complex weighted Bochner integration, disintegration
and identification of the geometric weight. Check strictness separately
if extending to the positive version of the full theorem.

For complex scalar curvature S₀, shrinking coefficient a and vertical
complex dimension r put S = S₀ − ar, Q = ∇f and R = Ric(Q,Q). Transport
the **ambient** volume, including the horizontal Jacobian, divide by
a fixed base frame and normalize by exp(−2adt) for base dimension d.
If ρ is the factor relative to the initial measure with local density
m₀, prove ρ′ = −2Sρ, S′ = R and the fiber Levi identity for
**−log(ρ m₀)**. The relative factor alone equals one at time zero
and therefore cannot give the required initial curvature.
The normalized moments then give (log ∫ρ)″ = 4 Var(S) − 2 E(R).
The application needs 2 Var(S) ≤ E(R). Induced fiber volume alone
loses the horizontal Jacobian. See the [independent review](Review.md#independent-smooth-source-review-through-b29101b1).

## Li–Zhang

Yu Li and Junsheng Zhang, arXiv:2607.25644v1, 28 July 2026, §4.2–3,
especially Proposition 4.4. PDF SHA256
`3511362fd557aed8c35b80d150f1bf7650ef965a6befd85bdb7c184e6b07fa66`.

At lines 603–618 Xu–Zhang need almost everywhere strict positivity
of the limit determinant. Proposition 4.4 gives a uniform pointwise
lower bound for the rescaled metrics over compact sets. Retain that
stronger goal. The source uses weighted L² bounds, a mean value
inequality with noncollapsing and a parabolic Schwarz estimate. The
later study of the birational locus is independent of this call.

**Initial comparison to test.** For Hamilton-normalized F, set L = Δ − ∇F·∇
in real conventions. Use LF = 2a(n−F) and |∇F|² ≤ 2aF. For a
homogeneous holomorphic h of rate λ, Bochner gives
LU ≥ −2(λ−a)U for U = |∇ Re h|². Test for exponential integrability
by weighted cutoff integration with F and h. For p = λ/a−1 ≥ 0,
test (F−C)^p as an exterior supersolution of L+2ap for sufficiently
large C. The intended comparison uses the adjoint test exp(F/2)
times a compact cutoff in F. Control the error of smoothing the
positive part before passing to the limit. Treat p < 0 by vanishing.
A global bound U ≤ C′(1+F)^p then combines with homogeneity and
F(Φ_t x) ≤ exp(2at)F(x) for t ≥ 0 to control the differential in
the rescaled metric. This would give a reusable estimate for finite
families without any projectivity assumption. Integrability, comparison
and the application to actual coordinates all remain to be checked.

**Preferred energy argument.** Ordinary Bochner and Cauchy–Schwarz
give L√U ≥ (a−λ)√U on U > 0. If λ > a, put q = (λ/a−1)/2,
choose C > n + 2 max(q−1,0) and put P = (F−C)^q on F > 2C.
There LP < (a−λ)P. Use the divergence of P²∇(√U/P) with respect
to exp(−F) times volume. Test above a threshold M exceeding the
compact core bound, using the square of a cutoff times a smooth
increasing function of √U/P−M vanishing below zero. The estimate
ψ²/ψ′ ≤ c s² on s > 0 gives the energy bound by ∫ U exp(−F).
The function s₊²/(1+s₊) is only C¹ at zero. Use a smooth flat
transition or justify passage from smooth tests. The threshold
removes any issue at zeros of U. For λ = a use P = 1 and anchor
constancy at a point. For λ < a take P = 1 and let M decrease to
zero. See the [review](PrerequisiteReview.md) for the signs.

For u = Re h or Im h and a decreasing compact cutoff η(F), the
weighted divergence of η(F)u²∇F has integral zero. Its integrand is
η u²(2a(n−F)+2λ) + η′u²|∇F|². This bounds the weighted mass of
u² outside a fixed compact sublevel by the mass inside. Testing
Lu = −λu with η(F)u gives ∫ηU = λ∫(η−η′)u² in the same measure.
This route needs only the Gaussian weight at exponent one.

## Reuse decisions for the resumed proof

The earlier source assessments above are planning records. The
[earlier comparison proof](README.md#theorem-12-3) uses an analytic substitute
for the fibration input under nonnegative Ricci curvature. The direct
image, volume and leaf calculations are separate from that substitute.

* The [basepoint-free theorem](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/MMP/BasepointFree/Basic.lean)
  applies in arbitrary dimension. The [input data](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/MMP/BasepointFree/ProofData.lean)
  require a proper variety, a klt pair with effective boundary, a nef
  Cartier divisor D and a positive rational a such that aD−K−Δ is
  ℚ-Cartier, nef and big. In a reduction along the lines of Sun–Zhang
  (3.16), clearing denominators D = mL would suggest a = z/m. The
  analytic quotient, algebraization, klt and positivity arguments
  would still be needed. The [MMP](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/Morphisms/SteinFactorization.lean)
  and [Stacks](https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/Noetherian.lean)
  Stein factorizations concern scheme morphisms. The proper
  holomorphic map here needs analytic connected fibers. We use
  [the proper submersion argument](../../LeanGeometry/Geometry/Kahler/ProperSubmersionFiber.lean).
  These candidate interfaces were read at source level. The
  [MMP manifest](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/lake-manifest.json)
  pins a different Mathlib revision. No MMP or Stacks file or
  dependency was added.
* TauCeti has [curvature comparison for Riemannian submersions](https://github.com/TauCetiProject/TauCeti/blob/400c973755de58fa2b4774520d5ba0c5e58c7359/TauCeti/Geometry/Manifold/Riemannian/Submersion/Curvature.lean).
  Our local calculation starts with a pulled-back form and a
  pointwise kernel, before the metric on the base has been proved
  flat. The proof transports the induced form of a complete
  horizontal leaf to the base. The [homothety lemma](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Geodesic/Naturality/Homothety.lean)
  concerns transport of geodesics, while this step needs a global
  parameterization and maximality of the leaf.
* The supported Qin curvature pullback results and the pinned
  TauCeti Levi-Civita product and model-space curvature formulas
  enter the [local isometry](../../LeanGeometry/Bridges/Kahler/LocalIsometryScalar.lean)
  and [product](../../LeanGeometry/Bridges/Kahler/EinsteinProductScalar.lean)
  proofs. This uses the maintained modules in [the source index](../../docs/upstreams.json).
  At 60ce6aff the 28 additional direct Qin imports were recorded,
  all within the same 1,502 maintained modules. There is no change
  to the vendor code, licenses, toolchain or package pins.

## Distance comparison at 532e5a1b

The [compact bounds](../../LeanGeometry/Bridges/Kahler/ShrinkerDistanceSeed.lean)
and [distance supports](../../LeanGeometry/Bridges/Kahler/ShrinkerDistanceSupport.lean)
adapt parts of [differential-geometry v1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f),
commit `260d78bde1734eea2c25ed8b015c254d680f481f`. The original
`Geometry/Metric/RicciSoliton/ScalarLowerBound.lean` includes 296
archived modules in its transitive closure. It has no maintained
Lake target in this checkout. The local adaptation takes only the
comparison ingredients. In particular it bounds Ricci directly on
compact sets, uses the shortened minimizing segment up to its endpoint
and allows any positive seed radius and any Bakry–Émery lower bound.
At `39344ee7` the [upper-support maximum principle](../../LeanGeometry/Bridges/Kahler/ShrinkerDriftNonneg.lean)
and [scalar application](../../LeanGeometry/Bridges/Kahler/ShrinkerScalarNonneg.lean)
complete the argument in the connected Kähler case. See the
[review](Reviews/sz02/R-SZ0-Final.md) for conventions and scope.

Each modified file identifies the original sources, authors, copyright
and changes. Keep the [license](../../external/differential-geometry/LICENSE),
[notice](../../external/differential-geometry/NOTICE) and
[source map](../../external/differential-geometry/SOURCE_MAP.json).
The source column below is relative to `DifferentialGeometry/`.
The five suffixes refer to `ShrinkerDistanceSupport` and its four
supporting modules. The seed estimate also uses the pointwise bound
from `Geometry/Comparison/BonnetMyers/RicciPointwise.lean`.

| Local module suffix | Source | Original Git blob |
| --- | --- | --- |
| Geodesic | `Geometry/Metric/MinimizingSegment.lean` | `7498932377147cee49303e591655754da8605575` |
| Geodesic | `Geometry/Comparison/Variation/NoConjugatePoints/MinimizingSegment.lean` | `586e0aadcadc53e7ac726b8f4207a9a192a7ce1e` |
| Trace | `Analysis/InnerProductSpace/Trace.lean` | `c4a70d8b3d93791248b98d42623b52047590e199` |
| Trace | `Geometry/Connection/MetricTrace/LineSplit.lean` | `7f0cf47f82604a9fc6e41ed29e386800025c693c` |
| Hessian | `Geometry/Comparison/Hessian/AlongGeodesic.lean` | `6c90c43314590647a09f8a478563fc7131fbd420` |
| Hessian | `Geometry/Connection/ChartBridge/Scalar/Laplacian.lean` | `75ee3b51ff2729c3962969189777ab8687530ff1` |
| Hessian | `Geometry/Comparison/Laplacian/Radial.lean` | `21aa0bb9c3b1828caa69c98c812615c7ba254338` |
| Calabi | `Geometry/Comparison/Distance/Calabi.lean` | `d0b99419e4d107a667bd7d76df5f5bb64aeca966` |
| Calabi | `Geometry/Comparison/Volume/RadialComparison.lean` | `bd3cd782f20ebb9939afe7ef3c79e1da9e4a917c` |
| Main | `Geometry/Metric/RicciSoliton/ScalarLowerBound.lean` | `f49f74b0466b004ca278574bd07b2199b3ed9f3a` |

At 6bb42dc9 the 15 added direct entry points all belonged to the
existing 1,502 maintained Qin modules. The upstream inventory, vendored
code, Lake configuration and dependency pins are unchanged.

## Additional candidates for Sun–Zhang

The [local handoff](LocalPause.md) records exploratory routes for
Theorem 3.1 and Proposition 3.10. These include the compact cut and a
graded trace argument. The review of [MMP](https://github.com/AxiomMath/MMP/tree/53e5ba1a99cff54a19cae10b910942ef991710e2)
and [Stacks](https://github.com/AxiomMath/Stacks/tree/ea58435651f8d008abd1b5ec5e534e75a56957bb)
was at source level. In particular their algebraic Stein factorization
requires a proper morphism of schemes. Analytic realization, normality,
connectedness of the analytic fibers and torus compatibility must still
be proved for the same map. No external algebraic theorem is assumed.
