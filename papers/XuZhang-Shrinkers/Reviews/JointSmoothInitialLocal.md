# Initial judgment of joint smooth route

Joint_smooth_review, revision 5c641d4fdbaebc4952a01839230312b50e0f3a0c.
See JointSmoothExpectationLocal.md (SHA-256 698aff1c879af1be251aa53d1949d75b2c6ef428d68f6d854af274ba54d2ed4e)
for source edition, line ranges, inputs, goals and disclosure of the
user-provided context. No prior review, index or roadmap has been opened
at this stage. I have advised the lead of the material concerns below.
I did no library work. The lead told me a revision is in progress. This
record concerns the stated earlier revision only.

**Initial verdict.** I find the three endpoint statements mathematically
faithful. The amplified aligned statement really puts the projection and
product on the same space. The proof contains an independently complete
whole-space argument used to construct the fibration. The local
measure-to-metric and second Bochner arguments are genuine deductions.
I do not approve an unqualified claim that the whole composition follows
Xu–Zhang's own dependency order at this revision. The supplied submersion
and the direct image application have already used saturation and the
global parallel frame on X. This is a method objection, not a cyclic
proof or a missing premise on callers. In particular it also affects any
unqualified fidelity claim for the use of 1.2 in either corollary.

## Input and witness comparison

* RicciShrinker.lean defines a complete metric by a smooth Riemannian
  inner product exactly equal to that induced by w and completeness
  for its induced distance. The remaining fields are positive Kähler
  form, a>0, holomorphic gradient on every chart and the soliton form
  equation. The smooth real potential has no fixed additive constant.
  The analytic complex atlas on Fin n → ℂ with the given connectedness
  and separation is an ordinary presentation of the standing manifold.
  I find no dimension, Ricci bound or additional geometric hypothesis.
* ShrinkerRegularSplitting.lean returns the prescribed dimension bounds,
  a single compact connected factor shrinker at the same scale with
  nonnegative Ricci and a single global homeomorphism with the metric and
  potential identities. HolomorphicProduct.lean uses complex analytic
  components and the actual product pullback, Euclidean block I/2 in
  the convention g=2 Re G. The square Jacobian is invertible by positivity
  of the source metric, which also gives local holomorphic inverses.
  This is the requested holomorphic isometry. The potential is an extra
  compatible Gaussian-plus-slice identity. Both endpoints are allowed.
* ShrinkerJointProjection.lean:151–174 constructs all data from one π,
  d, Φ, m. In particular (φ x).1=π x and every fiber fills exactly its
  prescribed slice. A priori the preliminary holomorphic trivialization
  and the final isometry need not use the same vertical coordinates.
  Their fibers are the same and no source assertion requires equality
  of the two vertical trivializations. The shorter exists_joint_projection
  discards the pointwise first-coordinate condition but is a direct
  consequence. The full aligned theorem and product theorem are the
  best entry points.
* Corollary 1.3 uses the product theorem and injectivity of the projection
  differential to N forced by positive Ricci in one chart at one point.
  HolomorphicProduct.lean:125–160 then gives k=0 and compactness.
  It does not call the alternative early compactness result.
* For 1.4, ConstantScalarFlow.lean first obtains the affine speed law
  from Hamilton, constructs both time directions without Ricci sign,
  integrates the scaled pullback equation and takes the negative-time
  limit. ShrinkerKahlerRigidity.lean uses 1.2, transfers scalar constancy
  to the same N and computes the complex trace a(n−k)−c. ConstantScalar.lean
  uses integration of the exact trace and vanishing of an exact primitive
  form to obtain the Einstein equation and a constant potential.
  ShrinkerRigidity.lean doubles the trace to pass to the real scalar,
  gives the same real Einstein factor and Euclidean dimension 2k.
  ShrinkerFanoRigidity.lean and RigidQuotient.lean provide a true
  quotient local isometry via the trivial group and the reverse direction
  via constant scalar on arbitrary such quotients. ShrinkerFirstChern.lean
  computes c₁ = a [b]/(2π), hence membership in the Kähler cone. These
  are compatible with the supplied interpretation of Fano and rigidity.

## Proof dependencies and limits

1. ShrinkerFibration.lean:94–98 uses simple connectivity and
   exists_smooth_projection from ShrinkerProjectionLimit.lean:48–58,
   88–90, via variance and a.e. projection. Then HorizontalBackwardProper,
   HorizontalBackwardCoordinates and HorizontalBackwardFrame.lean:57–61
   use a flat projection and extend a unitary parallel frame globally.
   The coordinates already have parallel orthonormal real and imaginary
   gradients, and give the exact radial limit. This information
   participates in constructing π. Simple connectivity itself uses a
   compact factor on the universal cover under the contrary hypothesis
   in ShrinkerCoverObstruction. That is a replacement for an external
   topological result, distinct from deriving the parallel frame on X.
2. The more direct problem occurs at ShrinkerFibration.lean:127.
   The proof supplies those parallel, orthonormal coordinate gradients
   to exists_anticanonicalImage_of_coordinates. DirectImageTranslations
   obtains ordered translations by isometries and a global holomorphic
   trivialization. Only the holomorphic part of the translations is
   used for the local family, and the rank-one curvature estimate
   itself is general for such a family. But the prerequisite and the
   application of the paper's direct image lemma have not been separated
   from this strong metric data at the joint entry. The exact radial
   formula is also consumed in the joint measure and metric assembly.
   Merely observing that the final product theorem is not invoked on X
   before the measure argument misses this material difference.
3. After the direct image step the curvature, rotated invariance,
   concavity and actual mapped volume are tied to the same m. The
   projection log-concavity hlog is consumed in both the global
   Proposition 3.5 and the regular geometry proof. The latter does
   not use the tuple hvol from the former directly. Both use
   ShrinkerMeasureSection.measure_eq_and_ae_frame_of_section on the
   same map and flow, through ShrinkerMeasureBall and PrimitiveLocal
   respectively. PrimitiveVolumeLimit obtains a lower density and local
   L¹ convergence by mixed volume and the vertical error estimate.
   PrimitiveRigidity applies the equality from concavity before
   deriving determinant saturation. The integer-time lower bounds and
   fixed-time equality a.e. in FiberDensity and PrimitiveConcavity are
   a valid way of handling exceptional sets. Degenerate d=0 is separate.
   The local coefficient is 2^d V_F, with 2^d converting the Hermitian
   determinant to real volume. ShrinkerRadialMeasure and
   ShrinkerRadialFiberVolume identify actual rescaled measures and the
   fiber volume, including the radial determinant normalization.
4. ShrinkerRegularGeometry.lean:121–190 obtains smoothness from regular
   fiber saturation and the flow lower estimate. ShrinkerFlatBase.lean
   derives the descended metric, kernel equality, involutivity, total
   geodesicity and first Bochner identity, and constructs flat coordinates
   before invoking the supplied radial identification. Its proof does
   not use the total geodesicity proof term hgeo to get flatness.
   HorizontalIntegralLeaf constructs entire horizontal sections directly
   from contraction and proves the metric is constant by homothety.
   This is a real leaf argument and a reasonable alternative to applying
   Petersen if described as such. The last normalization again compares
   to hRad, and the second Bochner formula supplies a fresh parallel frame
   for π itself. ShrinkerSubmersionProduct.lean:67–92 integrates this
   **later** frame and deduces compactness of N from a full compact
   slice. In particular there is genuine consumption of the geometric
   argument after measure saturation.
5. Distinguish formal derivation, which has no apparent circularity,
   from proof order. To resolve the strongest concern, isolate an
   analytic external input with no projection saturation, radial
   potential or parallelism as data in the Xu–Zhang chain, and derive
   all these facts inside it. If the independent proof of that input
   still constructs a parallel frame, explicitly report this difference
   and the precise boundary. Calling the first reconstruction of the
   parallel frame a consequence of the measure argument would be false.

The downstream source goals were fixed before reading the candidate.
JointSmoothClientLocal.lean tests these via the four advertised modules,
including the stronger aligned use and both scalar conventions. A first
attempt failed at my own local notation binding. The corrected check and
its log are recorded separately. This initial judgment does not convey
a release, proof certification or author confirmation.
