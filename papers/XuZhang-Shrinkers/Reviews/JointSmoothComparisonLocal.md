# Joint smooth comparison at 5c641d4fdbaebc4952a01839230312b50e0f3a0c

Reviewer joint_smooth_review. This concludes the comparison at this
revision only. See JointSmoothExpectationLocal.md for the frozen-in-time
source reconstruction and disclosure, and JointSmoothInitialLocal.md for
my judgment before consulting earlier reports. I did no implementation,
proof repair or integration. The lead has indicated further changes. I
have not compared those here.

## Verdict and reconciliation

**PASS for Theorem 1.2, Corollaries 1.3–1.4 as statements, their joint
witnesses and the arguments of the corollaries given Theorem 1.2.**
**NOT READY for an unqualified assertion of the original proof order
from the shrinker hypotheses.** These are separate judgments. The full
reasoning is in the initial report. In particular I found neither an
excess geometric condition on callers nor a circular Lean derivation.

* At 06ff0385, SmoothEndpointsAlignedLocal and DirectAlignedLocal
  separated the faithful aligned tuple from two proof-order issues.
  Their concern about unlabelled slices and a merely local fiber
  coefficient was already resolved. My client confirms pointwise
  projection alignment and the same metric pushforwards. As explained
  in AffineFiberVolumeVerdictLocal and the direct-image review, a
  further call to fiber_volume_eq_of_radial_limit on this tuple retrieves
  the actual mass of each full immersed fiber, including the factor
  2^d in Euclidean density. AffineDescentVerdictLocal proves independent
  analytic descent. The joint proof can use its explicit equivariant
  flow, so it need not consume the more general descent theorem.
* The change since 06ff0385 in ShrinkerRegularGeometry and the new
  ShrinkerFlatBase and leaf modules resolves the earlier missing order
  **within** the regular geometry step. I agree with LeafOrderVerdictLocal
  at this revision. Entire horizontal leaves and their constant metric
  are obtained by the contracted gradient flow and give flatness of the
  descended metric prior to the second Bochner calculation. Total geodesy
  is proved. The argument does not deduce completeness by ambient
  geodesic continuation via that assertion.
* The other concern remains. In this revision the preliminary affine
  map already uses saturation, smooth projection and a global parallel
  orthonormal frame on X. The same parallel data are passed into the
  direct image application. It is fair to say the curvature calculation
  itself only needs the holomorphic trivialization. The supplied radial
  comparison is used to calibrate the labels, not to establish the
  intervening leaf flatness. The frame used for the final product
  is freshly obtained downstream from curvature and volume arguments.
  These observations do not turn that later derivation into the first
  proof of parallelism.
* ComplexRigidityVerdictLocal and FanoProductVerdictLocal with
  FanoProductRecheckLocal concern the proof of 1.4 given 1.2. My
  scope confirms those conclusions. Scalar constancy reaches the
  backward flow before the sign assumption. The compact integration
  fixes the same Einstein factor, the Gaussian dimension k is complex,
  and c₁ in the Kähler cone is the analytic Fano interpretation. Neither
  the direct image review nor the rigidity review claimed an unrestricted
  source-order judgment on 1.2. I have not extended their claims to
  arbitrary nontrivial holomorphic families, higher rank, general
  singular bases or a sign-free structural theorem.

## Reproduction

From LeanGeometry, using the provided shared gate, the command
`../scratch/xzcheck ../scratch/JointSmoothClientLocal.lean` exited 0
with warnings fatal and autoImplicit disabled. During this check HEAD
moved by documentation-only edits, with no change to the reviewed
mathematics or its imported source files. This uses the existing compiled
imports. No independent clean build, repository-wide axiom audit, CI or
author confirmation is claimed. A previous attempt had my own local
notation declared before its parameters. After I moved that notation,
the file and successful log had the following SHA-256 digests.

* JointSmoothClientLocal.lean — a761fca45d784a68414fe3cb2ad809ed014b187efff7ea2aaffe5520ca401230
* JointSmoothClientLocal.log — 05a44ec828c87c1b5c32a341dccb881bf07be60251657e8e7c74f9134ea82891

The six examples test the product, one-point compactness, the joint
map/flow/density/limit/product, real scalar to the Euclidean quotient
and Fano factor, complex scalar to the labeled complex dimension and
Einstein factor with centered potential, and both directions of the Fano
equivalence. The eight transitive #print axioms checks all yielded just
propext, Classical.choice and Quot.sound.
