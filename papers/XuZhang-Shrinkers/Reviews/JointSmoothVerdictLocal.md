# Xu–Zhang joint smooth proof at 96f3c171e58eb8fd41080d0a0d899bc9c49fc422

Reviewer joint_smooth_review. Source is the supplied undated TeX of
Xu and Zhang, *On the Structure of Kähler-Ricci Shrinkers*, SHA-256
0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf,
especially lines 123–192, 233–303 and 319–818.

See JointSmoothExpectationLocal.md for the pre-candidate mathematical
target and context disclosure, JointSmoothInitialLocal.md for the
pre-comparison judgment on 5c641d4f, JointSmoothComparisonLocal.md for
reconciliation, and JointSmoothExtensionExpectationLocal.md for the
recheck criteria set before inspecting the new implementation. I had
the user's handoff including older mathematical suggestions and module
names. I first read the new joint composition after the expectation.
I contributed no implementation, integration, or proof repair.

## Mathematical judgment

**PASS** for the statements of Theorem 1.2 and Corollaries 1.3–1.4,
the simultaneous projection and product witnesses, and the revised
Xu–Zhang argument once given the stated analytic replacement for the
external fibration. The original hypotheses supply that replacement.
The revision addresses the earlier dependency objection inside the
Xu–Zhang application. No prior radial formula, saturation, horizontal
isometry or parallel fields are supplied to that application. Both
corollaries consume the resulting 1.2.

**Retain the qualification about the external prerequisite.** On X,
the proof of the analytic fibration itself still obtains a smooth
projection and parallel fields by the independent whole-space method.
In its simple-connectivity proof the auxiliary splitting occurs on
the universal cover in a contradiction argument. Thus it remains
inaccurate to say that the entire derivation from the shrinker hypotheses
first ever obtains a parallel frame at the end of §3. The external
replacement is stronger on the analytic features used here than the
generic regular-locus fibration. It yields an everywhere regular affine
base, a scalar rate and a biholomorphic trivialization. This does not
prove the general polarized algebraic structure theorem, the arbitrary
varying-family direct-image theorem, or the sign-free version of either.
The assignment allows replacement of such external prerequisites.
I found no newly imposed geometric input to any endpoint.

## What changed and what is consumed

1. ShrinkerAnalyticFibration.lean:38–94 supplies a proper holomorphic
   submersion Z, equivariant gradient flow, full regular set, and a
   holomorphic trivialization with compact connected zero fiber. Its
   witness includes a Kähler form on the fiber and a linear reindexing
   of model spaces. No metric identity for the trivialization or
   relation of this fiber form to a product metric is required by the
   receiving theorem. The geometric data are produced by the stronger
   preliminary argument identified above. There is no call to the
   final metric splitting theorem for X to recover Z.
2. ShrinkerFamilyProduct.lean:147–172 and 265–273 is an independent
   application to a caller-supplied family. It uses only properness,
   holomorphicity, the full regular set, the differential law
   dZ(Q)=a Z, the holomorphic trivialization and the gradient flow,
   in addition to the shrinker and Ricci sign. In
   ShrinkerNormalizedFamily.lean:103–144, surjectivity of the differential
   gives d≤n. SubmersionNormalization forms a complex right inverse on
   the metric orthogonal complement of the kernel at one point and
   identifies its Hermitian metric with the standard one. This is
   elementary pointwise linear algebra. There is no assumption about
   the metric on other fibers. Invertibility gives
   (A ∘ Z)⁻¹{A y} = Z⁻¹{y} for each y. SubmersionTrivializationChange
   reparametrizes by A⁻¹, retaining the entire zero fiber. The scalar
   dilation commutes with A. From here on π=A ∘ Z is fixed.
3. ShrinkerFamilyDensity.lean:78–121 applies the general compact
   trivialization direct-image lemma, retrieves the intrinsic squared
   L² norm of the anticanonical generator with its fixed normalization
   and integrability, computes curvature in all directions, and uses
   the actual pushforward for the rotation and orbit argument. Gradient
   flow uniqueness identifies the input flow with the smooth one.
   It passes this same density's log-concavity into the projected
   measure calculation. The earlier use of already parallel gradients
   in this application is gone.
4. ShrinkerNormalizedFamily.lean:145–152 obtains hRad **after** hlog.
   In ShrinkerNormalizedLimit.lean:58–115 the homogeneous differential
   estimate and the regular-fiber argument give the smooth projection.
   This still reaches the common local measure equality before
   determinant saturation, as detailed in the earlier reports. Then
   the first Bochner and leaf argument gives a flat metric and
   quadratic potential up to a linear map B. Horizontal surjectivity
   at the one normalized point lets every base vector be lifted and
   proves ‖Bv‖²=‖v‖² without prior global normalization. This fixes
   G=a‖π‖²/2. The compatibility of common gradient trajectories and
   decaying additive shifts is essential in comparing the limits.
5. ShrinkerFamilyProduct.lean:121–142 applies the measure, induced
   fiber-volume and regular-geometry results to that π, Φ and hlog.
   The global measure statement and projection step still assemble the
   same local measure proof separately. They do not rely on equality
   deduced by pushing forward an already split product. Recomputing
   the regular geometry in this assembly is a repetition of a proved
   implication, not a circular dependency. The second Bochner
   calculation for the actual π gives the frame used by
   exists_product_of_parallel_submersion. Its φ has first coordinate
   π everywhere. The sole extra linear isomorphism inside the leaf
   argument normalizes the metric and does not relabel the fibers
   again. The same product carries the centered Gaussian potential
   and the compact factor's Ricci sign.
6. The last two-file revision after 0e0f436e changes the entry points.
   ShrinkerFibration.lean:88–92 supplies Z to the general direct-image
   application. ShrinkerJointProjection.lean:152–156 passes precisely
   that kind of analytic input to the full independent family theorem.
   Thus the new argument is consumed by the public splitting theorem,
   not just made available as an unused alternative. The older clients
   retain their intended meanings. The compactness proof and the
   constant scalar, Einstein, finite quotient and Fano comparisons in
   the initial report remain unchanged. The latter uses complex k and
   real dimension 2k with the true finite quotient realized by the
   trivial group. No blanket claim about all presentations being
   connected is needed.

## Explicit limits

The local leaf proof uses entire integral sections and contraction
to implement the Euclidean-leaf step, with total geodesy proved
alongside it. It does not derive metric completeness via a separate
general ambient-geodesic continuation theorem. The rank-one estimate
is sufficient for the supplied holomorphically trivial family. Every
point of that affine base is regular, so no extension across a singular
base is required. The Fano conclusion uses positivity of the first
Chern class in the analytic Kähler cone. This review does not prove
an algebraic equivalence of definitions. Theorem 1.5 is outside scope.

## Independent verification

I ran the following from LeanGeometry through the shared gate with
warnings fatal and autoImplicit disabled. Each exited 0.

| Command | Checked revision | Log |
|---|---|---|
| `../scratch/xzcheck ../scratch/JointSmoothFamilyLocal.lean` | 0e0f436eb68f9e3f3118cd8c4c1b2aff7917c7ed | JointSmoothFamilyLocal.log |
| `../scratch/xzcheck ../scratch/JointSmoothClientLocal.lean` | 96f3c171e58eb8fd41080d0a0d899bc9c49fc422 | JointSmoothEndpointRecheckLocal.log |
| `../scratch/xzcheck ../scratch/JointSmoothEdgesLocal.lean` | 96f3c171e58eb8fd41080d0a0d899bc9c49fc422 | JointSmoothEdgesLocal.log |

The family client imports ShrinkerFamilyProduct alone with the placeholder
checker. It derives the whole original Z-fiber/slice identity with
label A y, normalized measures, the global radial limit, density and
product jointly for an arbitrary caller-supplied family. Four named
assert_no_sorry checks and corresponding transitive axiom checks passed.
The two files changed between these revisions are downstream of this
module. The original six endpoint examples passed unchanged at the final
pin. The eight transitive axiom sets contain only propext, Classical.choice,
Quot.sound. The edges client also checks those eight names via
assert_no_sorry.

For an additional check the edges client follows compiled constant types
and bodies in LeanGeometry modules, traversing private names as well.
The direct-image and normalized-limit application reaches 1934 local
declarations, including local volume saturation, the first Bochner
identity and the Euclidean leaf. It does not reach the independent
provider, preliminary projection/frame, the harmonic-coordinate frame,
ordered translations or the metric product. The full family theorem
reaches 2199, including the second frame and product, without the
independent provider. The provider reaches 2749, including the earlier
projection, frame and auxiliary cover product, without the family
application or final splitting theorem. The two corollaries reach both
applications via the regular-fiber 1.2. In particular the compactness
proof excludes the alternate early compactness theorem. This focused
inspection confirms the named dependencies and exclusions in the log.
The source comparison above establishes how the data actually flow.

SHA-256 for each independent client and successful log follows.

| File | Digest |
|---|---|
| JointSmoothFamilyLocal.lean | fe53d326fc258c7ba7559a84c937a88daae0818c8c5d1af31d2e81bf2c9612c3 |
| JointSmoothFamilyLocal.log | 078612c4f4e6d40621be797efdb25492ec1a9aec0866426fef9ebcda1b7f7fad |
| JointSmoothClientLocal.lean | a761fca45d784a68414fe3cb2ad809ed014b187efff7ea2aaffe5520ca401230 |
| JointSmoothEndpointRecheckLocal.log | 05a44ec828c87c1b5c32a341dccb881bf07be60251657e8e7c74f9134ea82891 |
| JointSmoothEdgesLocal.lean | 19d666b7b11dd5cf88307e661fb4d39f5269e365b4be21e454d689ef22bdc043 |
| JointSmoothEdgesLocal.log | 9b2a82e6302be6e2833edddbd20bd8f41dfcef0d808a893708bbc32657932e2a |

These focused checks use available compiled imports and do not constitute
a clean build, a whole-project audit, author confirmation, CI, or release.
