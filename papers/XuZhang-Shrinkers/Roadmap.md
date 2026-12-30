# Xu–Zhang proof roadmap

## Current task

**Resumed from 47237b41 on 30 December 2026** on
`feat/xu-zhang-kahler-shrinkers`. Preserve the local environment and
[handoff](LocalPause.md). Theorem 1.2, Corollaries 1.3 and 1.4 and
Theorem 1.5 remain unfrozen. No PR or merge. Read the root AGENTS.md
first and return here after compression. Use Megaloogle and the shared
five-slot Lean wrappers. The earlier run is closed.

**Active dependency.** Prove the regular Kähler reduction and log pair
of Sun–Zhang pp. 6–7, including (3.3)–(3.16). First construct compatible
complex quotient charts and prove the Ricci equation on them, then
justify its interpretation as a current on the coarse quotient. The
global algebraic statements of 3.1 and the simple connectivity in 3.10
remain open. No preliminary splitting. Every item needs an actual client,
strict checks and transitive axiom audit. The integrator registers,
builds and commits the results.

* SZ0–2. [Independent review](Reviews/sz02/R-SZ0-Final.md) through
  `c71d5c0c`. The scalar sign, properness, finite covers, compact
  simple connectivity and both complete flows are proved sign-free.
* SZ3–11, 14. [Review](Reviews/sz02/R-SZ3-Reconciliation.md) through
  `d9c0f0d1`. The proof uses the Schwarz displacement estimate for
  small subgroups and pinned TauCeti for the torus. The Hamiltonians
  require no previous simple connectivity. See [reuse](Prerequisites.md).
* SZ12–26, 31. [Review](Reviews/sz02/R-SZ12-Supplement.md) through
  `ad037c1b`. [The soliton torus](../../LeanGeometry/Bridges/Kahler/ShrinkerSolitonTorus.lean)
  satisfies Lemma 3.3. [The chosen circle](../../LeanGeometry/Bridges/Kahler/ShrinkerSolitonCircle.lean)
  has an interval of compact connected regular levels with finite
  cyclic stabilizers. Simple connectivity of one ordinary quotient in
  the interval still needs proof. All three reviews concern local results.

| Item | Required result and use | Dependency or candidate revision |
| --- | --- | --- |
| SZ27 | Local models for proper orbit quotients with stabilizers retained | 3740a7a1 |
| SZ28 | Linearize finite holomorphic actions and split off a nonzero complex orbit direction | bfcd7e59 |
| SZ29 | Extend real orbits to equivariant holomorphic flow boxes | 29e8d9ad |
| SZ30 | Smooth heights on nearby levels and an actual real transverse slice | 67848f45 |
| SZ32 | Generic stabilizer orders along reflecting hyperplanes | ede3c1f6 |
| SZ33 | Quotient metric, form decomposition and determinant identity | dafd9de6 |
| SZ34 | Restriction of the corrected potential to a nonholomorphic section | 86c3d75d |
| SZ35 | Build faithful finite quotient charts on the actual regular level | SZ26–30, 32, XHigh |
| SZ36 | Cancel the two Jacobian trace terms in straightened coordinates | SZ37–39, integrator |
| SZ37 | Derive the density potential and its two derivatives in the original atlas | (3.2), High |
| SZ38 | Pull back the coefficient matrix and soliton potential to a general holomorphic parametrization | SZ33, 37, 39, High |
| SZ39 | Prove that the logarithmic Jacobian correction is pluriharmonic | Complex differential calculus, High |
| SZ40 | Transfer the free locus and generic orders to quotient charts | SZ32, 35, High |

**Required proof order after the author's corrections at c061b5bf.**
Read the [new source requirements](Reviews/SourceOrderExpectationLocal.md).
Work toward the actual associated
polarized Fano fibration in Xu–Zhang lines 259–303, 539–550 and the
simple connectivity used in lines 778–784. The alternative proof
that supplies a trivialized holomorphic family after obtaining parallel
fields does not satisfy this request. Do not use a preliminary splitting
or whole-space rigidity to construct the fibration or prove the topology
in this route. The author authorized a branch push only.

1. **Sun–Zhang, pp. 5–12.** For a complete Kähler–Ricci shrinker at
   any positive scale, establish scalar nonnegativity, properness,
   the gradient and Killing flows, and finiteness of the universal
   covering without a Ricci sign. Check the compact case separately.
   These statements now have independent local reviews in the
   [review index](Review.md). Compact Fano algebraicity is still pending.
2. **Structure.** Starting with the normalized Hamiltonian circle, prove the
   reductions and their log pairs. Establish the high-level
   stabilization, generation, equivariant embedding and Stein
   factorization. The requested output of Sun–Zhang 3.1 is an actual
   polarized Fano fibration and quasi-projectivity. Prove 3.10
   independently of the smooth splitting. Search external Lean
   sources and verify the exact hypotheses and licenses before reuse.
3. **Xu–Zhang.** Work on the regular part of that same fibration,
   without assuming a globally smooth affine base or a holomorphic
   trivialization. Supply the direct image for varying complex fibers.
   Use the original descent, measure equality, saturation, Bochner
   identities, complete horizontal leaves, density and global de Rham
   argument. Recheck the dependencies of 1.2 and both corollaries.
4. **Corollary 1.4.** Keep the original wording “is rigid”. Its
   Kähler conclusion is directly the global holomorphic isometry
   with a compact Fano Kähler–Einstein manifold times the complex
   Gaussian, with no quotient group in this statement or deduction.
   Keep the complex dimensions, the backward pullback identity,
   and the integral on that same factor. The [direct conclusion](../../LeanGeometry/Bridges/Kahler/ShrinkerFanoProduct.lean)
   at 6ed87c0c [passes given 1.2](Reviews/SourceOrderCurrentLocal.md).
   Replace its dependency on the earlier proof of 1.2 when the required
   proof is available. The general Riemannian quotient comparison is
   separate from the paper target.
5. **Theorem 1.5.** Preserve the independently checked singular
   argument. Recheck users affected by any shared change. Before a
   new freeze, obtain current independent judgments and author
   confirmation. Changes to the registered upstream entries mean
   the branch checker requests main-library evidence at the final
   head. Run it again for the actual destination and revision.

## Earlier analytic route through 96f3c171

The following passes and qualifications describe the earlier
development only. Reuse individual proved inputs where applicable.

1. **Separation of the family proof.**
   At 5c641d4f the direct image still received the auxiliary parallel
   frame. This has been resolved in the application. The replacement
   for the external fibration input (74daad79) supplies a holomorphic
   family. The normalization of a single differential (3c6f4092) and
   change of labels (68cae210) fix π = A ∘ Z. The direct image for a
   given family (07784947) and radial limit from the regular-base
   argument (88c760a3) are combined at 8242fb5a. The complete family
   theorem (0e0f436e) uses the same π for the measures, horizontal
   geometry and actual product. The [proof dependency test](../../test/independent/XuZhangJointSmoothEdges.lean)
   checks that no preliminary frame, whole-space projection or
   supplier is used in this family theorem, and that both corollaries
   reach it via Theorem 1.2.

   The nonradial steps already checked are the first Bochner Hessian,
   backward endpoints (87cee996), holomorphic convergence (985995b1),
   kernel and base dynamics (8217e5f1), entire sections (8103ae4b),
   maximal leaves with constant induced metric (53b6dec7), smooth
   descent (f3d2c3ff), variable Levi geometry (c151b56f, 77c56a3e),
   transfer of the metric from the leaf (b04e2d70, 905c4719), and the
   flat base with rigidity of the rates (dc3a61fe). Corollary 1.4 now
   gives the complex trace in dimension n−k at bf6a2c68 and the
   equivalence of Riemannian rigidity with the compact Fano
   Kähler–Einstein product at fe2afa56. The topological supplement
   applies to connected coverings.
2. **Analytic fibration input.** The whole-space argument supplies a
   smooth limit, without assuming an algebraic fibration. Use its
   parallel frame and proper growth (91cf9730) for holomorphic
   coordinates Z with 2G = a‖Z‖². The gradient rate is c8cbbf20.
   Proper holomorphic submersions to a complex vector space have
   connected fibers by local convexity and properness (e091dad3).
   All values are regular and the flow descends uniquely (249d5acf).
   The resulting map, the full regular locus and its common flow
   were first obtained at e1b10d44. The new input theorem retains
   a marked holomorphic trivialization and a positive reference
   form on the zero fiber. It gives no product metric, parallel fields,
   density or radial formula to the application. The construction already
   uses the parallelism from the auxiliary projection estimate.
   This method uses a stronger auxiliary projection estimate than
   Sun–Zhang. It does not prove their general structure theorem.
3. **Xu–Zhang §3.** For a given homogeneous projection, the local
   differential bound (839c2328), simultaneous fiber atlas and
   concavity (0926b5a6) give a smooth parallel limit at 5a63bc5c.
   The measure and transport results at 939d828c give μₛ = ν = μ
   with the weak Levi form of G/a on the regular base. The normalized
   mixed volume disintegration (f6bc46c6) identifies its coefficient
   with 2^d V_F first almost everywhere (8b32ddab) and then on
   every regular fiber (71cf3d17). Proposition 3.5 at cf361795 uses
   the same projection and volume at every time. The component
   quotient case also gives transport at negative times (93def7f2).
   The local L¹, monotonicity and saturation steps give the projection
   in the proof of 7abae659. At 7cc5657c each compact connected
   regular fiber fills an entire slice, giving compactness. The
   rank-one argument now gives all directions on holomorphically
   locally trivial families over an arbitrary complex base (22830f05).
   The general case of varying complex structure and the higher-rank
   direct image theorem are separate from this application.
   In the earlier version a1916425 the shrinker supplied one π, a holomorphic
   trivialization by the preliminary parallel gradients, the tensor
   frame and its L² integral, all-direction curvature, JW invariance
   and orbit concavity. The Jacobian and chart changes (39279103,
   89f1b02c, 76653ca1) give concavity of the normalized projected
   measures on all regular balls. The actual direct image proof was
   passed explicitly to the three consumers in d6c2f1de. Their
   general forms (8177fe16) retain the direct fiber estimate by default.
   The [radial formula](../../LeanGeometry/Bridges/Kahler/ShrinkerRadialMeasure.lean)
   at d512777d and the [horizontal isometry](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularGeometry.lean)
   at 641296ad use this same π. A constant shift has no effect on G.
   The actual induced volume of each fiber is the same Euclidean
   density at every point by 25a8ad07. This uses the weak Levi identity
   for the radial potential from ea7d6fd3, including d = 0. For the
   analytic descent of functions and flow without a prescribed action,
   see abb1c6a0. The two Bochner arguments in 1735e409 identify the
   real Hessian of G/a and the parallel lifts of the Euclidean frame.
   They give the parallel projection and horizontal curvature using
   1d9aa2cd. Integrating the very same coordinate gradients at f19ab557
   identifies every labeled slice and only requires one compact fiber.
   The oriented frame is available globally here, so the proof does
   not need a density extension from a smaller regular locus.
   The auxiliary construction still trivializes the family and uses
   a splitting on the cover before the measure argument. The product
   metric of X is obtained after that argument in the joint proof.
4. **Theorems and review.** Simple connectivity is now proved at
   33ce26f6. The auxiliary splitting and the positive-point
   corollary are at 893afbd7, with no topological assumption beyond
   the connected Hausdorff manifold setting. The regular-base
   splitting with centered Gaussian potential and Corollary 1.3
   are at 09f83768. Corollary 1.4 uses the complete gradient flow
   before any Ricci sign (c18a07be), then this splitting, compact
   integration (13b82c6d) and the real Einstein and trivial quotient
   witnesses with the same Gaussian potential (71cb85a8). See the
   [review index](Review.md#local-independent-reviews-after-the-cloud-handoff).
   1.5 passes at e7c2ab90 with the recorded conventions. Supporting
   smooth and growth reviews are at ee1dff2f and 7e96309e. Corollary
   1.3 and the two projection results pass at 1705842a. The five
   conditional §3 results pass at 939d828c. The metric fiber coefficient
   and transport pass at 87263895. The three smooth mathematical
   endpoints pass at 4d501d04. The joint route above supersedes that
   revision for the comparison of the proof.
5. **Possible extension of the fibration input.** Independently of the
   whole-space saturation argument, the proper C¹ limit from 7e96309e
   offers a test for rational perturbations at {G = 1}. Propagating
   cG ≤ dG(−Jη) ≤ CG by homogeneity would control the zeros of nearby
   generators. Constructing the compact torus, proper Hamiltonians,
   orbifold reduction, the algebraic basepoint-free input and enough
   global holomorphic functions would still require proofs. A proper
   psh exhaustion alone is insufficient. Do not import a stronger
   algebraic or index theorem as an unverified hypothesis.

## Compact covering obstruction

The universal covering (5180d8a9), lifted completeness and equation
(ae4f8e92, b7d55b6d) and proper lifted potential give finite deck
fibers. On this cover, parallelism (37159159), horizontal flatness
(730e7254), global frame (d7f4e63a), coordinates (91cf9730), and
ordered translations (521eb183) give a compact connected central
fiber with the restricted potential at 218591de. A nontrivial
fundamental group induces a free cyclic action on it (766727b8).

On that compact shrinker the weighted Dolbeault operator plus its
adjoint on exterior sections has a degree estimate and even coercivity
modulo constants (2bdd06eb). Local Friedrichs approximation and weak
duality give dense range (2b297327), and local Rellich estimates give
compactness in the graph norm (c72fbcb5). The smooth cyclic character
multipliers (1300520b) and the graph argument (9c850ebb) now rule out
the free action. No index or fixed-point theorem is assumed. At 039f3108 the
compact argument works with the weighted Ricci equation alone. It
derives invariance of the potential under holomorphic isometries and
no longer needs a holomorphic gradient.

## Whole-space projection and compactness

This auxiliary proof gives 1.3 without a topological hypothesis.
It also provides independently checked estimates for studying the
fibration input. It does not prove the regular-base measure statement.

Choose F = f+b ≥ 1 with |∇f|² ≤ 2aF, ε = exp(−2as), Fₛ = ε F∘Φₛ,
ωₛ = ε Φₛ*ω and G = lim Fₛ. The comparison at time T+log(R/r)/a
along unit speed minimizing segments now proves G/F → 1 at infinity.
For Uₛ = 2ε ∫₀ˢ F∘Φₜ dt we have ddC Uₛ = ωₛ−εω. The finite mixed
integral formula (6f3e4a4a) uses the coefficient u+vε in the comparison
volume. The rank argument (a22d857d) selects the maximal almost
everywhere rank, with strictly positive leading coefficient. Together
with the scalar Laplace inequality (38aa90d4) it yields projection
and constant trace almost everywhere (c96eb83e) **assuming** that
v Var(G) ≤ E(G) under exp(−vG) for every v > 0.

The smooth tilt exp(−v(2εF+aUₛ)) and score Fₛ for 2vε ≤ 1 give
the required inequality (13265f51, d6c2f1e9). Orthogonality to
holomorphic functions in the noncompact estimate (0c7ec35e) follows
from rotation invariance, contraction of the backward flow and a
maximum principle on a compact sublevel (1797e169). Weak trace
regularity (895f2869) then yields the smooth projection. At a single
point of strict Ricci positivity, continuity excludes positive
limiting rank. Properness makes the entire space compact (1705842a).

Resume local drafts from the sibling scratch directory. The integrator
owns registration, commits, dependency builds and joint checks. The
local xzcheck and xzbuild wrappers share five compile slots. The
experiment ledger is outside the library. Each new topic needs a
strict client and an axiom check. Review remains revision specific.

## Cloud checkpoint

The remainder is the historical state at f054d378. Open tasks below
refer to that checkpoint. Use [Current task](#current-task) to resume.

The [dependency table](#dependency-graph-and-outstanding-milestones)
lists the four open connections for 1.2. The [prerequisite assessment](Prerequisites.md)
records the separate costs of Sun–Zhang, Berndtsson and Li–Zhang.
The [smooth review](Review.md#independent-smooth-source-review-through-b29101b1)
covers eight supporting results through b29101b1. The separate
[prerequisite review](PrerequisiteReview.md) at 5502a4b8 covers eight
specific results through 5fb0aaf5. Later work remains unfrozen.

* A5 (integrator). HomogeneousFlow at 9215b8a0 and
  HomogeneousGradient at 670daa10 derive diagonal equivariance,
  holomorphic germs and invariance of all regular strata directly
  from complex infinitesimal weights. FiberSlice at a4143ada and
  LevelManifold at 87235fd9 construct a manifold from local equations
  without assuming a global target manifold. FiberBlocks at 5ed57ff8
  needs descent only over regular values. RegularFiber at afe6eb5e and
  RegularDescent at 9a594030 construct the analytic immersion and the
  descended potential. HomogeneousMetricLimit at 0c19eb14 combines
  these with the original gradient flow and one common limit tensor.
  No analytic direct-image or singular chain hypothesis remains there.
  Next construct the analytic projection, full measure of the regular
  locus, and global topology for D. Properness of the potential is A4.
* B1–2. FiberVariance at 6bcad67e proves the complex L² dual bound,
  FiberVarianceDerivative at 7ef45bf3 and FiberVarianceEnergy at
  b29101b1 show that zero antiholomorphic energy forces constancy.
  FiberVarianceField at 9ee090ee and FiberVarianceOperator at
  c2de70c2 provide smooth tangent sections and the operator product
  rule. FiberVarianceStokes at c8a847c3 gives the complex divergence
  theorem for arbitrary positive volume. FiberVarianceIBP at f8424351
  gives mixed integration by parts. At bdc438be the abstract estimate
  and its kernel criterion also apply to complex observables.
  The coordinate formula at 66679168, the positive trace and
  acceleration field at 232607c0 and the variance criterion at
  7973dea8 leave kernel regularity and the integrated Bochner
  estimate open. See `../scratch/variance-handoff.md`. FiberVariation at
  45995790 and FiberLogConcavity at ddefa8f3 give mass variation and
  log concavity from the variance bound. ScalarOrbit at 5eb0a15d gives
  S′ = R on the actual flow. MatrixEvolution at 0558fb7f,
  MatrixFlowVolume at 815751d3 and TransportedVolume at aa8978d0
  give the determinant derivative and a normalized ambient volume
  cocycle. ScalarTransport at 23241c84 and TransportRestriction at
  72728931 give the actual scalar transport and restriction identity.
  ScalarConcavity at 35df73ec reduces log concavity along compact
  families of trajectories to the Ricci variance inequality. Next
  identify the regular fiber integral with the ambient pushforward.
  Use the negative logarithm of the entire
  fiber density, including the initial density, for the Levi identity.
* B3. PrimitiveBall at 6a898373 supplies the whole preimage, local
  section and the regular projection on a ball. PrimitiveLower at
  82ab42a4 proves positive definiteness on every section from the
  differential estimate on homogeneous coordinates. IntegralBound
  at 0d69bbde, PotentialCutoff at 55f56e9d and WeightedCompact at
  a8f7ae3b provide a one-sided limit lemma, sublevel cutoffs and local
  finiteness. WeightedFlux at 18b2720e and ExteriorDrift at a4333309
  give the one-sided divergence principle. WeightedDivergence at
  a0ea9c51 gives cancellation for integrable flux. DriftMoment at
  ee5cbf3a and DriftEnergy at 5119cdac give mass, first moment and
  Dirichlet energy criteria without a prior energy assumption.
  The next check is the joint specialization to u with
  ⟨∇F,∇u⟩ = λu, L_f u = −λu, L_f F = c − dF and d > 0. See the
  [intended bounds](Pause.md#homogeneous-growth).
  The [energy comparison](Prerequisites.md#lizhang) is preferred
  over the initial exterior adjoint test.
* F15–17 (primitive). The normalized transgression, distributional
  constancy and local estimates are now combined. PrimitiveMassLimit
  at a125ecc1 supplies the positive common factor and vanishing of
  residual trace mass from weak base tests and dominance.
  PrimitiveRadon at 18f2ce4f and PrimitiveMeasurable at 23964f30
  remove the measurable density assumptions. PrimitiveVolumeLimit at
  0c1696a4 supplies the actual pushed Riemannian density, lower bound
  and local L¹ convergence for the normalized positive forms.
  PrimitiveConcavity at 2e1b585f accepts a log-concave representative.
  PrimitiveSaturation at e126ab82 identifies equality in an adapted
  frame from saturation. PrimitiveSection at 286d5fa2 uses one
  section for all charts. PrimitiveOpenForm and PrimitiveAtlas at
  cb8af619 restrict the form and assemble determinant equality from
  an open cover of full measure. PrimitiveRigidity at d9560286 gives
  the saturation conclusion. PrimitiveLocal at 261604b4 uses the
  nonnegative time family at max(s,0) on a full regular ball.
  PrimitiveCriterion at 0d807be5 formulates section positivity and
  log concavity for the actual pushforward. PrimitiveRegular at
  8ca01d30 and PrimitiveProjection at 48e83209 assemble regular
  balls. PrimitiveZero at 32cd227d handles d = 0. PrimitiveFibers
  at 61f82b47 combines these with descent and flow uniqueness.
  For d > 0 both geometric estimates and the full-measure regular
  set are still needed. The common splitting and induced slice
  charts at 4c1095a8 supply the first inputs to the pending change
  of variables. See `../scratch/primitive-handoff.md`.
* A3–4 (cone). FiberMetricLimit at 81ce3026 combines the flow,
  descended potential, regular product charts and weak blocks. It
  assumes the proper projection, analytic descent law and compact
  holomorphic chains. The later A5 result removes the last two
  hypotheses. The first step toward existence is properness of f.
  Lake rejected `+DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs`
  as unknown. Its sources and PotentialGrowth are outside the pinned
  library roots. Keep pins and configuration unchanged. Hessian.Basic
  built. ShrinkerRealKoszul at 5e74efdb computes the real chart Hessian.
  ShrinkerRealChristoffel at a35e5e0f identifies the lowered chart
  symbols. ShrinkerRealHessian at 1ef4dd6c proves the equality for
  any potential with holomorphic gradient. The real interval estimate
  at cdce0ce9 bounds length from the index inequality, endpoint
  values and the scalar gradient bound. ShrinkerRealConnection
  at 50b34198 proves the metric, rotation and trace identities.
  The extended client at d3fe0a3c checks all eleven public types.
  The real Ricci contraction and direct geometric index inequality
  remain open. See `../scratch/real-bridge.md`.
* C4–7 (integrator). The pinned elliptic regularity build and
  separate DG scalar Bochner build were interrupted for this pause.
  The affected callers later built the latter and the required
  DG comparison modules. The TauCeti import remains unavailable.
  The scripts that would import new modules have been stopped.
  SmoothDistribution at 658e2a33 uses the actual SingularSupport
  module. Four consumer probes passed only with upstream signatures
  supplied as binders. Recheck with the real imports in the order
  [listed in the handoff](Pause.md#weak-limit-and-splitting).
* C3–6. HorizontalProjectionTrace at 9de98d24 gives projection and
  complex trace d on the actual flow. LeviTrace, LeviSymbol and
  LeviCoefficients at ed3fe0d8 give a globally smooth local operator
  with positive symbol. LeviDistribution and LeviSum at 05239097
  compute its distributional right side. The cofactor proof of
  smoothness of the inverse metric passed at 05dbb0af after the
  operator norm proof timed out. PrimitiveRestriction at bc9094ed
  identifies the weak matrix of a smooth potential, SmoothProjection
  at 816a63cd extends the identities to the entire chart.
  ProjectionGradient at d00f6fcb and ProjectedLimit at db6da690 prove
  ∇G = P∇f and |∇G|² = 2aG everywhere from the weak formula and
  almost everywhere identification. VolumeEquality at f7850426 uses
  one almost everywhere determinant hypothesis for the projection and
  for compactness in 1.3 with a proper surjection and a base chart.
* C1–2. SchurSaturation at d5daa836 and SchurHorizontal at 0328386d
  produce lifts preserving length. HorizontalRicci at 9f3ddc47 and
  HorizontalNull at 9054464a give nonzero Ricci-null vectors from
  volume equality at a positive base dimension. For 1.3
  [DenseCompact](../../test/LeanGeometryTests/ShrinkerDenseCompact.lean)
  at d13c7a09 proves compactness without D, assuming that equality on
  a dense set and one nonempty compact fiber in a base chart. These
  hypotheses remain to be proved. For 1.4 the scalar argument is
  checked but the splitting is open.
* S16. The positive-dimensional [client](../../test/LeanGeometryTests/ShrinkerSingularShrinker.lean)
  at 458e5d39 and the [point case](../../test/LeanGeometryTests/ShrinkerPointRigidity.lean)
  at 0c0ee485 passed the [fresh mathematical review](Review.md#theorem-15-independent-second-review)
  through 470aff93, including the projection and drift cutoffs.
  The [independent target](ConeExpectation.md) and verdict fix the
  scope. The change at 916aba39 reuses the general transition bound
  and the gradient chain rule. The direct client ShrinkerTransition
  passed, as did the affected shrinker clients in the joint run.
  Refresh the independent review for the new revision. Root
  compatibility, author confirmation and final delivery checks are
  outstanding.

## Earlier milestones

These notes record earlier reductions and checks. The current task
and handoff above supersede any earlier directions to proceed.

**S14–15.** The mixed test method in the
[review proposal](Review.md#proposed-shortcut-for-the-current-and-mixed-powers)
now has the following checks on this branch.

* [MixedProjectionNull](../../test/LeanGeometryTests/ShrinkerMixedProjectionNull.lean)
  at d5e84d17 cancels cutoff derivatives and proves that the discarded
  set contributes zero almost everywhere even for a degenerate tuple.
  It uses local inverses after completing the projection by one coordinate.
* [ProjectionMass](../../test/LeanGeometryTests/ShrinkerProjectionMass.lean)
  at 5c8c1fd3 uses Stokes against one on qⱼ ρ(u) ζ t. The signed
  densities have zero integral. All negative values are confined to
  a compact regular set. CutoffMass at 3aa51e20 gives integrability
  of the limit by Fatou.
* [AffineProjectionShell](../../test/LeanGeometryTests/ShrinkerAffineProjectionShell.lean)
  at f99241cd supplies the shell and the polynomial relation from
  the normal affine presentation. The perturbations have a common
  positive size. [ShellMass](../../test/LeanGeometryTests/ShrinkerShellMass.lean)
  at 1f72d088 removes them using the parallelogram law and multilinearity.

* [TestMass](../../test/LeanGeometryTests/ShrinkerTestMass.lean)
  at 7a419a6f bounds signed ambient Hessians by applying the positive
  estimate twice. [AffineRemoval](../../test/LeanGeometryTests/ShrinkerAffineRemoval.lean)
  at d8b97d91 gives the integral equality with no extra local mass
  assumption. Independent review covers this step and F7–10.
* [AffineRepresentative](../../test/LeanGeometryTests/ShrinkerAffineRepresentative.lean)
  at 80004b56 extends the equality to arbitrary complex matrix tuples
  and derives the compact regular test law by localizing a smooth
  representative. AmbientMixedChart at 70d79c94 proves independence of
  the regular chart. See the review below.

**S15 to S16.** AffineClosed at 4ca43b3e, CurrentTest at 2b6dbe03
and TestLocality at 7349d5be give compact support, additive scalar
tests and the finite partition argument. CurrentPotential at cc27bcfe
specifies the given current and its local potentials on all coefficients.
[CurrentPositive](../../test/LeanGeometryTests/ShrinkerCurrentPositive.lean)
at 3dbfeb72 proves positivity on decomposable tests from the Hessian
identity. [RadialCone](../../test/LeanGeometryTests/ShrinkerRadialCone.lean)
at a6984174 specifies the normalized metric and flows. GradientMoments
at 400cfd61 and AmbientMoments at 7bb566ab address every real power
including zero and the n! normalization. PointCone at c9a0a8ce addresses
the empty family of two-form components in dimension zero.

**S13 and S16 integrated.** The first Weyl build lost a concurrent read
of Lp.Exponent. Its retry and Harmonic.Analytic succeeded. WeakPotential
at 8e653b31 and RegularPotential at fff876ac use the actual imports for
a smooth representative. CurrentAgreement at dbdcdea0 identifies the
global current. NormalizedTorus at e3a49bb9 proves the joint volume
and radial assertions. SingularShrinker at c832c311 uses the given
current and its bounded weak local potentials. ChartLift at 248e704e
identifies the required lift with the immersion condition. The updated
client constructs the lift and converts all ambient gradient moments
against the unnormalized top wedge. The presentation and product
conventions are detailed in [the source index](README.md).

**S10 measure.** TruncatedVolume at 4af4f323 and AmbientProduct at
cac3431d recover the pushforward regular volume by strict truncations
for every positive reference metric. The convention is extension by
zero of the non-pluripolar measure. See [current targets](CurrentTargets.md)
and the [criterion](Criterion.md) for the distinct recursive product
and outstanding source convention.

**Previous S11–12.** The [affine rigidity test](../../test/LeanGeometryTests/ShrinkerAffineRigidity.lean)
at 7bbc32d8 now constructs positive coordinates, equations of the singular
set, the short finite projection and the canonical weight bound using
the same affine presentation. It proves the regular cone metric and
both pushforward volume identities including compact finiteness and
nullity of the singular complement. This does not yet identify the
given current there. The action on functions includes the complexified
dilations exp(−itξ). The compact torus alone acts by rotations.

[TorusFlow](../../test/LeanGeometryTests/ShrinkerTorusFlow.lean)
at eaf13139 now supplies both complex actions and all three regular
flow hypotheses from the infinitesimal rotation in affine coordinates.
SmoothAction proves invariance of the smooth locus by localization.
The charts have local ambient holomorphic lifts. Evaluation covers
all complex points. [CartierTensor](../../test/LeanGeometryTests/ShrinkerCartierTensor.lean)
and [CartierFamily](../../test/LeanGeometryTests/ShrinkerCartierFamily.lean)
convert an equivariant invertible module on the affine variety and
its tensor restriction into generating eigenframes on the same flow.

**Integration at 785e2ed5.** [TorusRigidity](../../test/LeanGeometryTests/ShrinkerTorusRigidity.lean)
uses Laurent coactions on functions and sections. Equivariance of the
anticanonical tensor on the smooth locus remains part of the geometric
input. It gives the real dilation pairing and rotation invariance,
a nowhere vanishing section and the regular cone geometry with
pushforward volumes. The strong public test passed. Independent review covers
the composite at 785e2ed5 and strict truncations at 4af4f323.
A new review must cover the weak and singular extensions.

**S7 checked.** On a compact neighborhood avoiding the other singular
points over u(o), apply the maximum principle with the penalty
|L−L(x)|² for L = (u,hᵢ) where hᵢ(x) ≠ 0. Its differential has a
nonzero kernel vector. Apply the estimate to φ and 2ψ−φ, both with
complex Hessian equal to the given positive form. This yields both
bounds from the local potential without a Hartogs assumption.
The regular vertex needs no projection.

**Method checked in W6.** On the affine model take ℓ = log ∑|hᵢ|² from
homogeneous equations of the singular set. LogSumSquares gives a
pluriharmonic lower support at each regular point. LogWeights gives
a global bound on |dℓ(∇f)| even with unequal real weights. Integrating
the gradient of ℓ times both smooth transitions gives uniform total
energy and vanishing energy on every inner f-sublevel. The cutoff
support is compact by properness on the ambient space. This bypasses
resolution for the particular tests here. ConeEquations groups equal
monomial weights before separating distinct real exponents.

**Background F1–13.** [Shrinker's limit](../../test/LeanGeometryTests/ShrinkerLimit.lean)
at 761f2dfa gives one shift b and one holomorphic gradient flow Φ with
F_t = exp(−2at)(f ∘ Φ_t + b) decreasing locally uniformly to a locally
Lipschitz G. G scales by exp(2at). The scalar estimate at aa45a234 gives
2 exp(−2as) ∫₀ˢ exp(2at) F_t dt → G/a locally uniformly by splitting
at a fixed large time. PrimitiveLimit at d99f7f7e gives the exact formula
ω_s = exp(−2as)ω + ddC U_s. PrimitivePairing at 04868dee identifies
the limit in directional weak Levi tests. PrimitiveVelocity at 01e4fd5f
identifies the limiting pairing on the gradient. PrimitiveGradient at
51924597 gives C¹ regularity of G and the derivative estimate.
[PrimitiveTensor](../../test/LeanGeometryTests/ShrinkerPrimitiveTensor.lean)
at 8545ea77 gives the C¹ potential, positive semidefinite limit
matrix, weak Hessian, coordinate change and homogeneity on one flow.
[PrimitiveSlice](../../test/LeanGeometryTests/ShrinkerPrimitiveSlice.lean)
at fc8a899a passes to the limit after restriction to any holomorphic
slice. PrimitiveCompactImage at e31b3b16 and PrimitiveDescent at
b20b379b give constancy on compact connected holomorphic images
and descent through a quotient. PrimitiveRestriction at 5f411041
compares two pulled-back matrices almost everywhere on the common
domain when the limiting potentials agree. PrimitiveBlocks at 4b5be51d
proves the horizontal block formula by comparison with one section.
PrimitiveSmooth at 5c849157, PrimitiveSchur at f5a9aba7, PrimitiveMass
at f1b09c47 and PrimitivePencil at 67458198 supply joint smoothness,
compact estimates, compact fiber integrals and differentiation of
finite multilinear expansions. Next derive the tested transgression
and determinant estimate for the actual forms. This
requires actual fibers in the final client. No uniform convergence of
metric coefficients has been established.
The pinned
DifferentialGeometry modules Flow.Complete and LinearGrowthComplete
are not exposed as build roots. Flow.CompactSupport built successfully
and its smooth-dependence theorem gives F4 without a support assumption.
The pinned Cheeger–Gromoll theorem needs a minimizing line. Two ends
do not supply it even for ℂ. Munteanu–Wang needs nonnegative sectional
curvature and everywhere positive Ricci. Neither eliminates A–D.

| Step | Owner | Next verified use | State |
| --- | --- | --- | --- |
| H1–H2 | volume, cone | VolumeVariation and GradientCartan give the trace and rotation identities | Checked, review through 05bf38c5 |
| H3–H4 | integrator | HamiltonLocal and Hamilton give the global constant and specialize to constant scalar | Reviewed through 35bef7a0 |
| R1 | integrator | Prove Ric(∇f,·) = 0 and infinitesimal invariance from the affine energy | Checked at ec382916 |
| R2 | volume | Differentiate gP = Ric | RicciEndomorphism at f98170a6 |
| R3 | cone | Constant first trace → constant higher traces → P² = aP and semidefinite Ricci | RicciTracePowers and RicciMoments tested on the algebraic inputs |
| R4 | integrator | Compose R1–R3 with only the original scalar and soliton assumptions | RicciSign reviewed at 498a1ba0 |
| S1 | cone | Remove the backward bounds from 1.5 using positive weights and a locally bounded potential at the vertex | ConeContraction at ba0adc0f |
| W1 | volume | Recover the uncut integral identity by Cauchy estimates and vanishing cutoff energy | ConeCutoff and local energy at f351ae9d |
| W2 | cone | Cauchy inequality for gradient pairings and the product chain rule | Reviewed at 901d4e16 |
| W3 | volume | Derive integrable uncut tests for sublevel-bounded u | ConeTestBounds at c6f47775 |
| W4 | integrator | Equip the same noncompact regular locus with smooth metric and gradient section, then apply compactly supported divergence | GradientDivergence and WeightedStokes reviewed at 72dd693d |
| W5 | integrator | Use the actual cutoff products in W4 to discharge both integral identities in W1 and W3 | ConeIntegration reviewed at ccaa5775 |
| W6 | volume, integrator | Obtain geometric cutoffs from a logarithmic potential | HomogeneousCutoff at b2cec1c6 and AmbientRigidity at e9ef9d69, reviewed |
| F1 | cone | Derive rescaled monotonicity on a shared interval from the actual shrinker | GradientMonotonicity at 8a26b713, reviewed |
| S2 | integrator | Differentiate the eigenform and construct the invariant potential | CanonicalPotential reviewed at 7217e2d8 |
| S3 | cone | Choose one frame from a weight decomposition and take the dual | CanonicalCoefficients reviewed at 7217e2d8 |
| S4 | volume | Transfer the actual weighted measure to the flat volume | ConeVolume reviewed at 7217e2d8 |
| S5 | integrator | Joint regular metric, measure and ambient radius | PolarizedCone at 3c04a405, reviewed |
| S6 | cone | Produce homogeneous defining equations from invariant polynomial zeros | ConeAffineEquations reviewed through dc90fbfe, ConeAffineFamily at d501ae64 |
| S7 | integrator | Bound the equivariant weight by the local potential | VertexWeight reviewed at dc90fbfe |
| S8 | volume | Construct u from the normal affine coordinate ring via codimension and Noether normalization | Reviewed at 3064852a |
| S9 | cone | Recover finite positive homogeneous generators from the algebraic torus | Reviewed at 5c9950a5 |
| S10 | integrator | Prove the global current and normalized measure identities including the singular set | AmbientProduct at cac3431d, AffineRemoval at d8b97d91 |
| S11 | integrator | Obtain complex flow, regularity and velocity from the Reeb action | TorusFlow at eaf13139, TorusRigidity at 785e2ed5 |
| S12 | cone | Construct the family of eigenframes from Cartier data | CartierFamily at 4d9f2ed7 and CartierTensor at 2cd3fe1f |
| S13 | cone, integrator | Bounded weak potential to a smooth regular representative | RegularPotential at fff876ac |
| S14 | integrator, volume, cone | Establish local mass and pass mixed tests through the singular set | AffineRemoval reviewed through d8b97d91 |
| S15 | volume, integrator | Recover the original current on all ambient test components | CurrentAgreement at dbdcdea0 |
| S16 | integrator | Use the original weak potentials, moments, current and polarization in one client | Positive dimension at 458e5d39, point at 0c0ee485, reviewed at 470aff93 |
| F2 | cone | Unique maximal trajectory and continuation by finite endpoint limits | GradientComplete at 928e6205 |
| F3 | volume | Metric speed, Cauchy criterion and limits | GradientEndpoint at a357bcb0 |
| F4 | integrator, cone | Smooth dependence and holomorphic slices of the complete flow | GradientFlow reviewed at 598f8344 |
| F5 | integrator | Pull back using the actual differential on all real times | GlobalMonotonicity reviewed at e994600c |
| F6 | integrator | Local Lipschitz estimates and convergence of normalized potentials | ShrinkerLimit at 761f2dfa |
| F7 | primitive, integrator | Time-integrated primitives and their Hessian | PrimitiveLimit at d99f7f7e |
| F8–9 | primitive | Identify the weak limit and prove C¹ regularity | PrimitivePairing at 04868dee and PrimitiveGradient at 51924597 |
| F10 | primitive | Construct the limit tensor and its transformation laws | PrimitiveTensor at 8545ea77 |
| F11 | primitive | Restrict to holomorphic slices before passing to the weak limit | PrimitiveDescent at b20b379b |
| F12 | primitive | Compare a local product chart with its restriction to a section | PrimitiveBlocks at 4b5be51d |
| F13 | primitive | Use Stokes to evaluate mixed transgression and control the Schur error | PrimitiveTransgression at f14fb3ef, PrimitiveEstimate at 8902ea33 and PrimitiveVertical at 6d967bef |

Local probes and checked scratch sources live in `/workspace/scratch`.
The resumption probe is `ResumeProbe.lean` there. It exposed the missing
Hamilton, global flow, fibration and splitting calls. Repeat with
`lake env lean -DautoImplicit=false -DwarningAsError=true` after building
the modules imported in the probe. Search the pins for equivalent
interfaces before relying on a name miss. Keep the pins fixed.

## Dependency graph and outstanding milestones

The [source record](Expectations.md) controls all input quantifiers,
single witnesses, dimensions, scale and endpoints. The integrator owns
each final client, tests and branch. The independent source reviewer owns
comparison to the manuscript. These milestones stay open until the
corresponding statements work from the stated inputs alone.

| Path | Required connection and present obstruction | Next consumer |
| --- | --- | --- |
| F | Construct a global holomorphic gradient flow with joint C² regularity. F1 gives the normalized speed bound for nonnegative Ricci. F2–F5 give global smooth dependence, holomorphicity and the actual differential. F6–12 give the weak limit. PrimitiveFibers now gives determinant equality from regular projection data and the two estimates in B. | Rescaling in 1.2. RicciSign bypasses this step in the sign argument of 1.4 |
| A | From the smooth shrinker prove the required analytic consequences of Sun–Zhang, global topology and descended dynamics. The regular fiber and horizontal data are currently inputs. | B, C, D |
| B | The transgression and mass limit arguments are checked. Prove the pushforward formula, weighted variance bound and sharp homogeneous differential estimate. | FiberDensityCurvature, FiberDensityMass, FiberDensityConvergence |
| C | From A and B construct the limit form with regularity, prove the product identity for eigenvalues and extend the projection. | HorizontalSpectrum, HorizontalSubmersion |
| D | Prove the geometric Bochner identities and parallelism, completeness and flatness of leaves, and a global holomorphic isometric product with the regular fiber. The current projection arguments work in fixed tangent spaces. | CompactFactor, ProductSlice, ProductShrinker |
| Theorem 1.2 | A → B → C → D, then obtain one actual Gaussian product and the compact shrinking factor with nonnegative Ricci from the given metric. | 1.3 and 1.4 |
| Corollary 1.3 | PrimitiveFibers uses positivity at one arbitrary point. It still needs the regular projection, connected regular fibers, the full-measure statement and, when d > 0, both estimates in B. | Compactness in the original topology |
| Corollary 1.4 | H + R → Ricci sign → 1.2 → ProductEinstein and RealProduct. Check the scalar convention and rigidity with trivial finite quotient. | Rigidity from constant scalar alone |
| S | Define the polarized klt variety and the singular shrinking current of Definition 2.7. Construct the invariant potential, contracting action and weighted measure on the regular locus. | W |
| W | Derive the weighted integration identity for the actual functions and measure, including cutoff limits at the singular set. Identify the vertex and establish the global singular volume equation. | ConeRigidity, ConeMetric and ConeMeasure |
| Theorem 1.5 | S → W → vanishing Ricci and cone geometry of the original current with its given polarization. Include nonisolated singularities. | Singular cone client |

## Real metric and properness

For the real bridge use the real Euclidean model and its existing
smooth metric. Identify the Christoffel correction with the chart
Koszul expression and get the actual hessFun on the same metric.
Then identify the real Ricci tensor and obtain Ric + Hess f = a g.
Check `Comparison.BonnetMyers.LengthBound.sum_index_form_weighted_frame_eq_integral`
and nonnegativity of the index form for a minimizing segment of length
L. For a Hamilton-shifted nonnegative potential F on a unit-speed
segment, F″ = a − Ric(γ′,γ′) and |F′|² ≤ 2aF. On bounded sublevel
endpoints, √F grows at most linearly in distance from the closer
endpoint. Test with w(t) = t(L−t) and integrate w² F″ twice. Control
the positive part of (w²)″ near the endpoints by this upper bound.
The scalar length bound at cdce0ce9 requires strict positivity.
Shift F by a positive constant when applying it. Its geometric
hypotheses still need the weighted frame and integration steps.

## Delivery gate

**Historical cloud evidence.** The [cloud verification](Pause.md#verification)
preceded the [local checks](LocalPause.md#verification). At d3fe0a3c the strict build of 349 changed
library modules and 348 registered clients passed. The transitive
audit covered 3407 declarations including 2163 private, with only
`propext`, `Classical.choice` and `Quot.sound`. Including the downstream
imports, the combined strict build covered 395 library modules and
553 clients. The extended audit checked 4321 declarations, 2428
private, with the same three axioms. All three independent Kähler
clients and the 12 affected topic entries passed. The full root
build, whole-library acceptance, revision-specific independent
review and author confirmation are still outstanding.

The later local pause remains in effect. Upon authorization to resume,
use the same branch and small checked commits. Reopen affected clients
and reviews. Preserve all four original claims. Only after they pass the
repository acceptance checks, and when publication is authorized,
check the contribution against current main and open one PR. Require
upstream CI. Do not merge.
