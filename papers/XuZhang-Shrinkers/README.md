# Xu and Zhang, On the Structure of Kähler-Ricci Shrinkers

**Paused on 31 December 2026 at the author's request.** See the
[latest handoff](BranchPause.md), [current task](Roadmap.md#current-task)
and [earlier regular reduction](ReductionPause.md). The sign-free scalar
argument, regular circle quotient charts and their smooth Ricci identity
are available. The [power chart calculation](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchRicci.lean)
identifies the coarse volume and the tested Ricci identity on those charts.
The full quotient current and its compatibility across singular strata
remain open. See the [review ledger](Review.md#resumption-from-b169b3d3).
The [previous local handoff](LocalPause.md) retains earlier work.
The [cloud pause record](Pause.md) is historical. Keep the four original claims separate
from conditional inputs and intermediate results.
The [prerequisite assessment](Prerequisites.md) records the three additional
sources and the scope of the public results needed for the smooth claims.

The [source record](Expectations.md) identifies the supplied PDF and TeX
by hash, locates the passages and sets out the required hypotheses and
joint conclusions. No erratum or change of statement has been adopted.
**All four claims remain unfrozen.** The author requires the associated
polarized Fano fibration itself and the simple connectivity input in
their original places. The [earlier analytic proof](Review.md#joint-review-at-96f3c171)
is a separate result. Its production of the input family already uses
parallel fields. Theorem 1.2 and its corollaries are open for the
requested proof order. The [cone review](Review.md#theorem-15-at-e7c2ab90)
covers both dimensions with the conventions described below. The
[reassessment](Reviews/sz03/Theorem15/Reconciliation.md) identifies the
remaining differences from the proof in §4. Follow the
[original singular argument](Roadmap.md#the-original-singular-argument) and the
[revised source criteria](Reviews/SourceOrderExpectationLocal.md).

The table lists available results for comparison. Joint acceptance and
upstream CI are outstanding.

| Result | Public application | Independent check |
| --- | --- | --- |
| Theorem 1.2 | [`exists_product_via_regular_fibers`](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularSplitting.lean) and [`exists_aligned_joint_projection`](../../LeanGeometry/Bridges/Kahler/ShrinkerJointProjection.lean) | [Common projection and product](../../test/independent/XuZhangJointSmoothClient.lean) |
| Corollary 1.3 | [`compactSpace_via_regular_fibers`](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularSplitting.lean) | [Dependence on 1.2](../../test/independent/XuZhangJointSmoothEdges.lean) |
| Corollary 1.4 | [`exists_fano_kahler_einstein_product_of_constant_scalar`](../../LeanGeometry/Bridges/Kahler/ShrinkerFanoProduct.lean) | [Direct product review](Reviews/SourceOrderCurrentLocal.md) · [Typed test](../../test/LeanGeometryTests/ShrinkerFanoProduct.lean) |
| Theorem 1.5 | [`ricciFlatCone_of_singular_shrinker`](../../LeanGeometry/Bridges/Kahler/SingularShrinker.lean) and [`ricciFlatCone_of_point_shrinker`](../../LeanGeometry/Bridges/Kahler/PointRigidity.lean) | [Both dimensions](../../test/independent/XuZhangCone.lean) |

## Smooth geometry, §1 and Definition 2.1

[IsKahlerRicciShrinker](../../LeanGeometry/Geometry/Kahler/RicciShrinker.lean)
uses a positive closed real (1,1)-form, the associated complete Riemannian
length metric, a smooth real potential with holomorphic metric gradient,
and Ric + ddC f = aω for arbitrary positive a. Here ddC is i∂∂̄. The
noncompact definitions in RicciDensity and ConeGradient agree with
the existing compact Kähler constructions. Connectedness is separate.
ProductScalar uses the complex trace. [ShrinkerRealScalar](../../LeanGeometry/Bridges/Kahler/ShrinkerRealScalar.lean)
proves the Riemannian trace is twice this scalar on the same metric.
[ShrinkerProper](../../LeanGeometry/Bridges/Kahler/ShrinkerProper.lean)
gives compact sublevels for the unshifted potential when this trace is
nonnegative.
The [metric client](../../test/LeanGeometryTests/ShrinkerMetric.lean)
checks the Einstein case at zero potential.

## Theorem 1.2, §3

The following describes the earlier analytic proof. The
[current task](Roadmap.md#current-task) records the open structural
theorems and the changes needed to implement the requested argument.

[ShrinkerRegularSplitting](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularSplitting.lean)
gives the holomorphic isometry, the common compact shrinker with
nonnegative Ricci and the original potential in Gaussian normal form.
The theorem is valid for d = 0 and d = n and all scales a > 0.
A more general regular-base argument in
[ShrinkerRegularProduct](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularProduct.lean)
works for a given homogeneous map with conull regular preimage. It
obtains a parallel limit via the local volume equality, integrates a
parallel frame and identifies every regular fiber with a full slice.

Xu–Zhang use Sun–Zhang to obtain the fibration and simple connectivity.
Under Ric ≥ 0 the [analytic construction](../../LeanGeometry/Bridges/Kahler/ShrinkerAnalyticFibration.lean)
supplies a proper homogeneous holomorphic submersion Z with compact
connected fibers, a marked holomorphic trivialization and a positive
reference form on the zero fiber. All values are regular. The construction
itself uses the auxiliary whole-space estimate, parallel fields and a
radial formula. It also uses a metric product on the universal cover in
the proof of simple connectivity. It gives no general algebraic structure
theorem for shrinkers of arbitrary Ricci sign.

The [family argument](../../LeanGeometry/Bridges/Kahler/ShrinkerFamilyProduct.lean)
can be called independently with any family of this kind. It receives
no parallel frame, compatibility of the trivialization with the metric,
radial limit, or equality of measures. A complex linear change of
coordinates A [normalizes one differential](../../LeanGeometry/Bridges/Kahler/ShrinkerNormalizedFamily.lean).
The direct image and all subsequent conclusions use π = A ∘ Z. This
distinction is checked by following [compiled proof dependencies](../../test/independent/XuZhangJointSmoothEdges.lean).

[ShrinkerSplitting](../../LeanGeometry/Bridges/Kahler/ShrinkerSplitting.lean)
retains the shorter alternative proof. The covering argument in
[ShrinkerSimplyConnected](../../LeanGeometry/Bridges/Kahler/ShrinkerSimplyConnected.lean)
uses this analytic construction on the cover and the compact Dirac
obstruction. See the [proof order](Roadmap.md#compact-covering-obstruction).

[ShrinkerJointProjection](../../LeanGeometry/Bridges/Kahler/ShrinkerJointProjection.lean)
gives one tuple of witnesses for the argument in §3, lines 284–303,
319–375, 539–701 and 743–793 of the supplied TeX. The rank-one tensor
frame and the L² metric come from the
[given holomorphic family](../../LeanGeometry/Bridges/Kahler/ShrinkerFamilyDensity.lean).
For the induced vertical density the integrand is the ambient
determinant divided by the vertical determinant in compatible frames
([density calculation](../../LeanGeometry/Bridges/Kahler/AnticanonicalImageDensity.lean)).
[DirectImageBundle](../../LeanGeometry/Bridges/Kahler/DirectImageBundle.lean)
establishes semipositivity in all directions on an arbitrary complex
base with local holomorphic trivializations.
[DirectImageBundleMetric](../../LeanGeometry/Bridges/Kahler/DirectImageBundleMetric.lean)
identifies the intrinsic norm of any base anticanonical vector in every
such chart, allowing different fiber models and arbitrary positive
vertical reference volumes. Variation of the complex
structure of the fibers and higher-rank direct images are outside this result.

[RotatedGradientDensity](../../LeanGeometry/Bridges/Kahler/RotatedGradientDensity.lean)
gives JW invariance from equivariance and preservation of the total
volume. [LogVolumeOrbit](../../LeanGeometry/Geometry/Kahler/LogVolumeOrbit.lean)
gives the second derivative with factor −2. The normalized log density
feeds [ProjectionDensityOrbit](../../LeanGeometry/Bridges/Kahler/ProjectionDensityOrbit.lean).
The Jacobian exponent is 2∑ⱼ rateⱼ − 2ad. The resulting concavity
is passed explicitly to the measure, horizontal and product proofs.
[ShrinkerRadialMeasure](../../LeanGeometry/Bridges/Kahler/ShrinkerRadialMeasure.lean)
fixes ν as the pushforward and gives the metric fiber formula locally.
The pullback by Ψₛ uses the pushforward by Ψ₋ₛ. Finally
[ShrinkerRegularGeometry](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularGeometry.lean)
gives the vertical kernel, real horizontal isometry, Laplacian 2ad,
parallelism and vanishing of curvature on the horizontal space.
The [weak Levi comparison](../../LeanGeometry/Bridges/Kahler/RadialFiberDensity.lean)
identifies the matrix of G/a on the base with half the identity
almost everywhere. The [global density theorem](../../LeanGeometry/Bridges/Kahler/ShrinkerRadialFiberVolume.lean)
then shows m(y) = m(0) for every y. Every fiber has that volume for
the induced form. This includes the base of dimension zero.

The [analytic descent argument](../../LeanGeometry/Geometry/Kahler/SubmersionDescent.lean)
gives the unique quotient flow without assuming a prescribed action.
For the constructed map the action is diagonal. The
[radial limit proof](../../LeanGeometry/Bridges/Kahler/ShrinkerNormalizedLimit.lean)
starts with the differential bound and the concavity just obtained.
The mixed-volume lower bound, local L¹ convergence and monotonicity
give equality on regular balls and then determinant saturation. The
zero-dimensional case has its own determinant calculation. Smoothness
and the first Bochner formula give Hess(G/a) = g(P·,·).

At this point the base metric may still vary. The [closed form argument](../../LeanGeometry/Geometry/Kahler/ClosedFormKernel.lean)
and [vertical bracket formula](../../LeanGeometry/Geometry/Kahler/HorizontalBracket.lean)
give involutivity and total geodesy of the horizontal distribution.
[HorizontalLeaves](../../LeanGeometry/Geometry/Kahler/HorizontalLeaves.lean)
also allows extension from a dense locus by continuity.
The [maximal horizontal leaves](../../LeanGeometry/Bridges/Kahler/HorizontalIntegralLeaf.lean)
are obtained as entire sections by contracting along the gradient flow.
The dilations force the leaf metric to be constant. Its
[transfer to the base](../../LeanGeometry/Bridges/Kahler/HorizontalFlatPotential.lean)
gives the [flat base and common rate](../../LeanGeometry/Bridges/Kahler/ShrinkerFlatBase.lean).
The one-point normalization now identifies G with a‖π‖²/2.

Only then does the second Bochner formula give parallel
[lifted gradients](../../LeanGeometry/Geometry/Kahler/SubmersionBochner.lean)
of the real and imaginary coordinates. Their [frame expansion](../../LeanGeometry/Geometry/Kahler/ParallelCoordinateProjection.lean)
gives ∇P = 0 and R(u,v)P = 0. The [prescribed-coordinate product](../../LeanGeometry/Bridges/Kahler/ShrinkerSubmersionProduct.lean)
integrates these same gradients. One compact fiber suffices. In
`exists_aligned_joint_projection` at 96f3c171 the first component of
the resulting isometry is exactly π. The fiber at y fills the slice
labeled y and the original potential has Gaussian normal form on this
very product.

The [compact case](../../LeanGeometry/Geometry/Kahler/CompactProduct.lean)
uses the original shrinker as the second factor, including in dimension
zero. The noncompact argument now has
[homogeneous differential bounds](../../LeanGeometry/Bridges/Kahler/ShrinkerHomogeneousBound.lean),
[scalar mass concavity on compact fibers](../../LeanGeometry/Bridges/Kahler/FiberVarianceConcavity.lean)
and [parallelism conditional on the regular-fiber estimates](../../LeanGeometry/Bridges/Kahler/SmoothVolumeParallel.lean).
The [current roadmap](Roadmap.md#current-task) distinguishes the
established arguments from extensions beyond the four applications.


[GradientMonotonicity](../../test/LeanGeometryTests/ShrinkerMonotonicity.lean)
uses the Hamilton shift and common local trajectory to test both
rescalings. [Trajectory](../../test/LeanGeometryTests/ShrinkerTrajectory.lean)
checks uniqueness under chart changes.
[GradientComplete](../../test/LeanGeometryTests/ShrinkerComplete.lean)
uses the speed bound, length metric and finite endpoint extension to
obtain a gradient trajectory for all real times through each point.
[GradientFlow](../../test/LeanGeometryTests/ShrinkerGradientFlow.lean)
gives one jointly smooth flow with holomorphic slices. Its differential
occurs in the actual rescaled metric in
[GlobalMonotonicity](../../test/LeanGeometryTests/ShrinkerGlobalMonotonicity.lean).
[ShrinkerLimit](../../test/LeanGeometryTests/ShrinkerLimit.lean) uses the
metric comparison and Cauchy inequality to get a common local Lipschitz
bound and local uniform convergence of the rescaled potential. It gives
homogeneity with the original scale. [PrimitiveTensor](../../test/LeanGeometryTests/ShrinkerPrimitiveTensor.lean)
identifies a positive semidefinite weak Levi limit on that flow and
gives a C¹ potential. [PrimitiveBlocks](../../test/LeanGeometryTests/ShrinkerPrimitiveBlocks.lean)
identifies the horizontal block almost everywhere in a given product
chart by first comparing pullbacks on the same domain.
[FiberMetricLimit](../../test/LeanGeometryTests/ShrinkerFiberMetricLimit.lean)
builds those charts, sections and weak blocks for one descended flow
and potential, assuming a proper surjective projection with the stated
holomorphic descent and compact chain hypotheses. The later regular-base
theorems use the compact connected complex fibers directly.

- **Volume.** FiberDensityCurvature derives the second derivative and
  concavity of the log density in holomorphic orbit coordinates.
  FiberDensityEstimate bounds the determinant error by the Schur trace.
  [The mass client](../../test/LeanGeometryTests/ShrinkerDensityMass.lean)
  combines FiberDensityMass and FiberDensityConvergence to deduce local
  L¹ convergence from tested transgression, normalized fiber mass,
  uniform convergence and matrix and pushforward data. The geometric
  application uses the mixed Stokes identity from PrimitiveNormalized.
  PrimitiveVerticalTest and PrimitiveDerivative compute the vertical
  pushforward on smooth tests, and PrimitiveConstantMeasure turns zero
  distributional derivatives into a positive constant density.
  [ShrinkerMeasureProposition](../../LeanGeometry/Bridges/Kahler/ShrinkerMeasureProposition.lean)
  gives μₛ = ν = μ on the same regular base, the weak Levi formula
  and intrinsic fiber volume on each ball. In Euclidean coordinates
  the factor is 2^d V_F. FiberDensity gives the equality and saturation
  steps.
- **Horizontal distribution.** HorizontalSpectrum uses the spectral theorem
  and the equality of pushforward measures to obtain a projection and its
  trace. HorizontalSubmersion recovers the horizontal isometry and kernel.
  HorizontalBochner and HorizontalDerivative prove the equality cases
  and projection derivative in a fixed inner product space under the
  stated Bochner and frame hypotheses.
- **After splitting.** HolomorphicProduct computes Ricci in a given
  holomorphic isometric product. [CompactFactor](../../LeanGeometry/Geometry/Kahler/CompactFactor.lean)
  shows that a nonempty compact connected fiber holomorphically immersed
  in the product with the dimension of the second factor fills a slice.
  ProductSlice proves holomorphicity of the inverse slice, its pairing
  formula and Ricci restriction. [The factor client](../../test/LeanGeometryTests/ShrinkerFactor.lean)
  applies ProductShrinker to that product and obtains the restricted
  potential, shrinker equation at scale a and nonnegative Ricci on the
  same compact factor.
- [The homogeneous projection theorem](../../LeanGeometry/Bridges/Kahler/ShrinkerHomogeneousProjection.lean)
  proves smoothness and parallelism given the stated regular fibers.
  [The simply connected case](../../LeanGeometry/Bridges/Kahler/ShrinkerZeroProduct.lean)
  uses the auxiliary projection argument to obtain a product.
  [The deck reduction](../../LeanGeometry/Bridges/Kahler/ShrinkerCoverObstruction.lean)
  proves that failure of simple connectivity would give a free compact
  action. [DiracFixedPoint](../../LeanGeometry/Bridges/Kahler/DiracFixedPoint.lean)
  excludes it even under the weighted Ricci equation alone.

## Corollary 1.3, §1

The source proof [`compactSpace_via_regular_fibers`](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularSplitting.lean)
uses Theorem 1.2. A point of positive definite Ricci curvature rules
out every positive-dimensional Gaussian factor. The [independent test](../../test/independent/XuZhangJointSmoothEdges.lean)
checks this dependency. [ShrinkerProjectionLimit](../../LeanGeometry/Bridges/Kahler/ShrinkerProjectionLimit.lean)
also gives compactness independently via the [whole-space argument](Roadmap.md#whole-space-projection-and-compactness).
Its [client](../../test/independent/XuZhangCompactness.lean) starts
with the real tensor equation.

[DenseCompact](../../test/LeanGeometryTests/ShrinkerDenseCompact.lean)
also gives a route before the final product theorem. At every point of
volume equality a positive-dimensional base supplies a nonzero direction
of unchanged length, hence a Ricci-null vector. The determinant of the Ricci
matrix is continuous and nonzero near the specified point. Dense equality
therefore forces a zero-dimensional base chart, whose compact fiber is open
and closed. The fibration and the corresponding equality are supplied above.


[The compactness client](../../test/LeanGeometryTests/ShrinkerCompactFactor.lean)
uses a splitting and a compact immersed fiber. Strict positivity at just
one point forces the second projection to have injective differential.
The dimension count removes the Euclidean factor, giving compactness
of the original space.

[The local monotonicity client](../../test/LeanGeometryTests/ShrinkerMonotonicity.lean)
uses nonnegative Ricci to obtain one Hamilton shift and a joint solution
of the gradient and linearized equations. Both the shifted potential and
the transported metric decrease weakly after scaling. Only a local time
interval is obtained.

## Corollary 1.4, end of §3

The statement on p. 3 is rigidity. In the [proof on p. 11](../../LeanGeometry/Bridges/Kahler/ShrinkerKahlerRigidity.lean)
the splitting is holomorphic and isometric, with factors ℂᵏ and Nⁿ⁻ᵏ.
Here n and k are **complex** dimensions. In the notation of the last
line of the proof, the scalar is the complex trace c and
Δℂ f_N = n − k − c at scale one. At arbitrary positive scale the
same identity gives a(n − k) − c. The trace vanishes and f_N is
constant on this same compact factor. Its Ricci form is aω_N.
The Riemannian trace of Ricci is 2c. In this simply connected setting
rigidity means precisely the global product. The [direct theorem](../../LeanGeometry/Bridges/Kahler/ShrinkerFanoProduct.lean)
retains the same isometry, the original potential f = a|z|²/2 + C
and the compact Kähler–Einstein factor with c₁(N) = (a/2π)[ω_N] in
the Kähler cone. Neither the statement nor its deduction introduces
a quotient group. The [focused review](Reviews/SourceOrderCurrentLocal.md)
accepts this step given 1.2. Its present invocation of 1.2 still has
the source-order gap recorded in the [handoff](LocalPause.md).

### Separate comparison with Riemannian terminology

The general metric definition is outside the requested Kähler proof.
[ShrinkerFanoRigidity](../../LeanGeometry/Bridges/Kahler/ShrinkerFanoRigidity.lean)
proves the implication `isRigid_of_constant_scalar`. It also proves
`isRigid_iff_exists_fano_kahler_einstein_product` for any connected
complete Kähler–Ricci shrinker. The [Riemannian definition](../../LeanGeometry/Bridges/Kahler/RigidQuotient.lean)
allows a finite isometric quotient of a real Einstein manifold times a
real Euclidean space of arbitrary dimension. Scalar curvature descends
through the local isometry and is constant. The backward-flow argument
then supplies the Ricci sign needed for simple connectivity and 1.2.
Every connected quotient covering of a rigid shrinker has trivial group.
The converse uses the isometry of the real product with a trivial quotient.
The [Fano calculation](../../LeanGeometry/Geometry/Kahler/ShrinkerFirstChern.lean)
gives c₁(N) = (a/2π)[ω_N] in the Kähler cone for any compact shrinker.
This is the analytic definition of Fano. No general projectivity theorem
or sign-free simple connectivity theorem is claimed here.

[ConstantScalar](../../LeanGeometry/Geometry/Kahler/ConstantScalar.lean)
proves the compact Einstein conclusion directly by taking the trace,
integrating it and applying Stokes to the exact primitive form.
It gives constancy of the potential on every connected component.
Given a product and compact factor, ProductScalar and ProductEinstein
transfer the curvature and prove that the very same factor is Einstein.
[The real product client](../../test/LeanGeometryTests/ShrinkerRealProduct.lean)
also obtains compactness from the fiber and uses RealProduct to transport
the pairing to the unit Euclidean metric in real dimension 2k. This is
the product case of rigidity with trivial quotient group.

[The gradient-flow client](../../test/LeanGeometryTests/ShrinkerPullback.lean)
requires a global holomorphic gradient flow with the stated C² regularity
and now obtains |∇f|² + c = 2af from the constant scalar. FlowVariation commutes space and time
derivatives, GradientVariation applies Cartan’s formula, and
GradientPullback evaluates the transported metric in changing charts.
ShrinkerEvolution integrates on a fixed complex line and takes the backward
limit to prove Ricci nonnegativity. The metric evolution is derived here.

[The local sign client](../../test/LeanGeometryTests/ShrinkerSign.lean)
uses just the shrinker and constant complex scalar. Hamilton gives one
constant |∇f|² + 2S − 2af on the preconnected manifold. RicciInvariant
gives contraction and Lie derivative zero along the gradient. The trace
recurrence for P = g⁻¹Ric then yields P² = aP and nonnegative Ricci
including at critical points. No global flow is required here.

[ConstantScalarFlow](../../LeanGeometry/Bridges/Kahler/ConstantScalarFlow.lean)
constructs the complete flow from the affine squared speed, without
assuming Ricci nonnegativity. It proves the pullback identity on pairs
of vectors and takes the backward limit as in the manuscript.
[ShrinkerRigidity](../../LeanGeometry/Bridges/Kahler/ShrinkerRigidity.lean)
applies the regular-base splitting to this sign. The same compact
factor is Einstein for the real Ricci tensor. The actual quotient
by the trivial finite group has the product metric, and the original
potential is a centered real Gaussian plus one constant.

## Theorem 1.5, §4

The final calls are
[SingularShrinker](../../LeanGeometry/Bridges/Kahler/SingularShrinker.lean)
in positive dimension and [PointRigidity](../../LeanGeometry/Bridges/Kahler/PointRigidity.lean)
in dimension zero. [XuZhangCone](../../test/independent/XuZhangCone.lean)
checks both. See the [binder inventory](Reviews/ConeBindersLocal.md)
and [scope comparison](Reviews/ConeVerdictLocal.md) for the analytic
presentation of the affine variety, the equivariant Cartier data,
upper regularization, the non-pluripolar product and the factorials.
The proof works with these presentations directly. It does not perform
a conversion from abstract schemes or prove an equivalence with a
separately defined recursive Bedford–Taylor product.

[The regular-locus client](../../test/LeanGeometryTests/ShrinkerConeRigidity.lean)
combines ConeRigidity and ConeMetric. ConeNormalization fixes a single
additive constant via Cartan's identity. ConePositivity uses backward
orbit bounds to obtain the sign and characterize stationary points.
ConeEnergy uses cutoffs and weak tests, and ConeRegular proves vanishing
Ricci and the potential identities. ConeFlow and ConeMetric give the radial
homeomorphism on the positive set and the pairing dr² + r²g on angular
and radial vectors for that same shift, with flow regularity as stated.
ConeMeasure extends proportionality across a common null complement
given the weighted equality on the regular set.

[ConeContraction](../../test/LeanGeometryTests/ShrinkerContraction.lean)
derives contraction, the backward bounds and the punctured domain from
positive homogeneous coordinates, an embedding and local potential bounds.
[ConeCutoff](../../test/LeanGeometryTests/ShrinkerConeCutoff.lean) obtains
local energy via Fatou and removes the singular cutoff from a bounded
test under explicit energy, domination and cut integral hypotheses.

[The weighted volume client](../../test/LeanGeometryTests/ShrinkerWeightedStokes.lean)
proves the compactly supported weak equation for u = φ − f with the
given metric. ConeDrift supplies a single constant via Hamilton and
Cartan. The divergence bridge compares the real and complex densities,
then applies the pinned compact-support theorem to the smooth section
exp(−f) T ∇u. This works on a noncompact, possibly incomplete manifold.

[AmbientRigidity](../../test/LeanGeometryTests/ShrinkerAmbient.lean)
uses a finite family of holomorphic homogeneous equations for the
singular set. The two smooth cutoffs are functions of f and the logarithm
of the sum of their squares. The first gives compact ambient support.
The second excludes the singular set. Integration against the gradient
of the logarithm gives the energy estimates, without a resolution in
this argument. Local bounds on the invariant potential and positive
ambient weights give the sublevel and backward bounds. This client
proves regular-locus Ricci vanishing and the radial homeomorphism with
zero set exactly over the vertex.

## Progress on the actual measures and singular locus

[AmbientRigidity](../../test/LeanGeometryTests/ShrinkerAmbient.lean)
uses the actual weighted volume and constructs the cutoffs for a
regular locus described by homogeneous functions. From finite weight
sections [CanonicalPotential](../../test/LeanGeometryTests/ShrinkerCanonicalPotential.lean)
gives one dual density and an invariant potential.
[ConeVolume](../../test/LeanGeometryTests/ShrinkerConeVolume.lean)
tests the measure comparison under change of reference metric.
[Vertex](../../test/LeanGeometryTests/ShrinkerVertex.lean)
extends regular homogeneity by density and excludes other singular
zeros using properness.
[PolarizedCone](../../test/LeanGeometryTests/ShrinkerPolarized.lean)
combines the canonical measure comparison with the regular warped
metric and ambient radius, conditional on the affine data and the
bound at the vertex.
[AffineRigidity](../../test/LeanGeometryTests/ShrinkerAffineRigidity.lean)
derives this bound from a bounded local potential on the regular charts.
It starts with a normal domain, ordinary generators and an action on
functions including the complexified dilations. It constructs the
positive coordinates, the equations and the projection and proves the
volume identities for the pushforwards on the ambient space.

[TorusRigidity](../../test/LeanGeometryTests/ShrinkerTorusRigidity.lean)
applies this to the split torus with Reeb velocity specified only in
the given affine generators. It constructs the complexified action on
all points and on the smooth locus. It uses a Laurent coaction on the
invertible anticanonical module and its natural tensor restriction.
One section yields the same volume and potential identities. The radial
flow is a homothety and rotation preserves the ambient potential.

[AffineRemoval](../../test/LeanGeometryTests/ShrinkerAffineRemoval.lean)
allows mixed ambient tests to meet the singular locus. The proof uses
finite projections and a signed compact bound before taking limits.
[CurrentPotential](../../test/LeanGeometryTests/ShrinkerCurrentPotential.lean)
specifies the local and global current identities on those tests.
[AmbientProduct](../../test/LeanGeometryTests/ShrinkerAmbientProduct.lean)
identifies the strict truncation product with the regular volume
extended by zero, for a potential with the prescribed regular Hessian.

[SingularShrinker](../../test/LeanGeometryTests/ShrinkerSingularShrinker.lean)
combines these conclusions for the original current in positive dimension.
The caller supplies all nonnegative real moments against the ambient top
wedge, including q = 0, and the holomorphic affine immersion. It derives
the local chart lifts. WeakPotential and RegularPotential give a bounded
smooth representative on regular charts from the distributional equation.
CurrentAgreement and CurrentPositive identify the given current with
the Hessian of F−F(o) on every ambient coefficient and prove positivity
on decomposable tests. NormalizedTorus gives both complex flows, the
radial metric for r² = 2(F−F(o)), upper regularization and the normalized
volume law for a single nowhere vanishing section.
[PointRigidity](../../test/LeanGeometryTests/ShrinkerPointRigidity.lean)
treats dimension zero. The entire variety is regular in this case.

**Scope of the [independent mathematical pass](Review.md#theorem-15-independent-second-review) at 470aff93.** The affine presentation
uses complex points of a normal finitely generated domain, a connected
dense regular locus, the complexified torus in split coordinates and an
equivariant invertible module for an anticanonical Cartier power with
its natural regular tensor. Neither klt nor current invariance is used
as a separate premise. The conventions are positivity of the weak
Hessian with upper extension and the non-pluripolar product defined by
strict regular truncations and extension by zero. No equivalence with
local ambient psh extensions or the recursive Bedford–Taylor construction
has been proved. See the [criterion](Criterion.md) and
[review](Review.md#from-local-weak-tests-to-the-original-current).

## Verification at `41075170798357c5ed7378e1b75fbb74ac7a973b`

This historical check covers the original 32 modules. Later checks
are recorded in the [review index](Review.md#joint-review-at-96f3c171)
and the [cloud handoff](Pause.md#verification).

The 32 new library modules and their 32 registered clients built together
under `lake build --wfail`. The clients include 87 distinct
`assert_no_sorry` checks. The repository's transitive audit inspected
258 declarations including 112 private declarations across the 32 modules.
It found only `propext`, `Classical.choice` and `Quot.sound`.

To repeat the focused checks in Bash from the repository root, use the
base and proof revisions below.

```bash
set -eu
base=9e547bf38b6d9bc983cf9afde51b6927f2e76054
proof=41075170798357c5ed7378e1b75fbb74ac7a973b
mapfile -t modules < <(git diff --name-only "$base" "$proof" -- LeanGeometry/Geometry/Kahler LeanGeometry/Bridges/Kahler |
  sed 's/\.lean$//;s@/@.@g')
mapfile -t clients < <(git diff --name-only "$base" "$proof" -- test/LeanGeometryTests/ |
  sed 's/\.lean$//;s@^test/@@;s@/@.@g')
lake build --wfail "${modules[@]/#/+}" "${clients[@]/#/+}"
lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean \
  --external "${modules[@]}"
```

The static import check covers the library and test tree. The new modules
are direct imports and leave the public root import graph unchanged.
The separate root freshness check required rebuilds of unrelated modules
including LeanGeometry.ClosedBall. At that revision the root build, the whole-library
audit and upstream CI were still pending.
