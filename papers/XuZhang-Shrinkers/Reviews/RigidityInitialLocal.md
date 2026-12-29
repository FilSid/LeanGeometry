# Initial independent comparison of the available Corollary 1.4 ingredients

Reviewer `rigidity_review`, after preserving `RigidityExpectationLocal.md`.
No previous assessments, comparison index, reports or proof-author explanation
consulted before this initial assessment. The lead has indicated more code is
being developed. This review concerns the actual existing declarations at
`57afebea5f7c0d270ae8d163a3abcea89dd9b03f`. The head moved while reading,
so I checked the scoped worktree diff against that hash. The newly untracked
`ConstantScalarGradient` and `ConstantScalarEvolution` are outside this verdict.

## Initial judgment

**Conditional pass for the real product, Einstein metric and finite quotient,
pending for the full source claim.** From the given holomorphic isometric split
with positive compact connected factor I can use the actual Riemannian scalar
hypothesis to recover that same factor's Einstein equation as a bilinear
identity for its real Ricci tensor, constancy of f on every compact slice,
and the global isometric trivial quotient in real dimension 2k. Selecting a
zero-dimensional Euclidean block or a point factor is allowed. The full
source client is still missing at this snapshot. No such product may be
requested as an extra premise in a final corollary.

* `RicciShrinker` uses the supplied smooth positive closed (1,1)-form, its
  length distance, real gradient and scale a>0. `ClosedForms` stores zero
  outside chart targets but all evaluations use valid chart points.
  `LeviTransform`, `ConeGradient` and `RealMetric` implement
  dᶜf = −df∘J/2, ω(∇f,Jv)=df(v), g=ω(·,J·). Invertibility follows from
  positivity. `RicciDensity` uses −ddᶜ log det, with log on the positive
  locus. `ShrinkerRealBilinear`, `ShrinkerRealSoliton` and
  `ShrinkerRealScalar` connect the Kähler equation, real Ricci tensor
  and twice the Hermitian trace. The private trace lemma acknowledges
  the vendored DifferentialGeometry ScalarTrace adaptation. The pinned
  tree carries the Apache-2.0 license, NOTICE and source information.
* In `HolomorphicProduct` the homeomorphism and the differential in
  every valid pair of charts pull back the block matrix with I/2.
  This is unit real Euclidean metric under the given convention.
  Positivity makes the full square differential invertible. Its local
  inverse is used in `ProductSlice`. The log determinant separates into a
  constant, the log squared holomorphic Jacobian and the compact block.
  `ProductScalar` uses the genuine Ricci pullback and trace contraction.
  `ProductShrinker.shrinker_slice` (namespace `IsHolomorphicProduct`)
  restricts the given f on each slice, and `ProductEinstein` uses that
  restriction with the same b, a and scalar c/2. No sign is required here.
* `ConstantScalar` at this revision gets the zero trace by comparing extrema
  and then uses Stokes to annihilate an exact primitive form. Compact
  pluriharmonic rigidity gives componentwise constancy. The result is
  correct. The requested direct integration of the constant Laplacian in
  line 817 should be reviewed separately if substituted for the extrema.
* `RealProduct` uses a real orthonormal basis and both tangent vectors,
  a globally defined map, and a common N projection. `RealProductQuotient`
  uses the bottom subgroup of homeomorphisms, the actual orbit quotient
  and its quotient topology. The inverse orbit projection defines the
  quotient metric coordinates. Finiteness and metric preservation are
  proved. The shared-chart clause of `IsProductMetricIsometry` would be
  restrictive for arbitrary isometries but holds for the identity here.
  The extracted real isometry does not expose the map from the complex
  Euclidean block, nor does it assert a quadratic formula for f there.
  The metric conclusion is strong, but an explicit Gaussian potential
  witness is still needed for the requested soliton interpretation.
* `Hamilton.affine_gradientSq` includes the additive constant. The older
  `RicciSign` uses infinitesimal trace moments. The manuscript instead
  integrates the actual pullback and passes to negative infinity, available
  with flow and Hamilton data in `GradientPullback` and
  `ShrinkerEvolution`. The older `GradientFlow` assumes Ric ≥ 0.
  A noncircular source endpoint must derive flow completeness before
  that sign and then consume a proved Theorem 1.2.

## Client and limits

From `LeanGeometry`, `../scratch/xzcheck ../scratch/RigidityProductClient.lean`
exited 0 with warnings fatal. The client SHA-256 is
`c7b473c3133fb456069ce32ff92eb9d57242eadfbd097f35d7af4881fd4f146f`.
The check of `RigidityReview.same_factor` consumed both real bridge imports
and `RealProductQuotient` directly. Its `assert_no_sorry` passed, and
`#print axioms` on the client, `einstein_factor`,
`metricScalarAt_eq_two_mul_scalar`, `real_product`, `trivial_quotient`
and `trivialGroup_isometry` returned only propext, Classical.choice,
Quot.sound. A first scratch-only version needed an explicitly instantiated
rewrite for the canonical metric. The scoped source scan showed no proof
placeholders and corresponding unit tests are present in
`test/LeanGeometryTests.lean`. This was a direct Lean client with existing
build products, not a fresh whole-library build, root-import check,
library-wide axiom audit or CI. It does not check a final source endpoint,
supply author confirmation or authorize a freeze.
