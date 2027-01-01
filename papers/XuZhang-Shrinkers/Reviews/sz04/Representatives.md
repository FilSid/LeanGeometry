# Representatives, support and complex Hessians

## Source expectation

Before disclosure the independent reviewer read [the same sources](Ratio.md#expectation-from-the-sources)
in the same editions and passages, with matching digests. For (3.4)
fix the normalized Hamiltonian, the effective perturbed action and one
nonempty regular reduction. All the terms use the same test. On the
ordinary quotient one expects local ambient representatives to give
the same pullback on each chart. It suffices to compare smooth fields
on free lifts and extend by continuity. To commute the complex Hessian
with pullback one needs a holomorphic lift and an equality of germs.
The compact support belongs to the test downstairs. Its ambient
representatives need not be compactly supported. Differentiate the
full products with cutoff functions before summing.

## Initial judgment

Over `ca3e4db0` the five new and two revised modules, with their tests,
in tree `5fcf1a15e7e23c5783d44b96e3015a6ec5ce70f6` give the following
conditional conclusions.

- [One-sided support](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleLiftedTests.lean)
  now requires vanishing only after pullback, on one lift, off the inverse
  image of a compact subset of the common image. Both tests have the
  prescribed support bound. The previous calls still work.
- [The two sums](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRepresentatives.lean)
  agree for local representatives whose pullbacks are compatible above
  the free locus. The ambient space is fixed within each finite family
  and can differ between the two families. Density extends equalities
  of continuous fields before integration.
- [The complex Hessian](../../../../LeanGeometry/Bridges/Kahler/TestComplexHessianPullback.lean)
  is natural under a complex $C^2$ map at the center when the ambient
  form is real $C^2$ at the image and the pullbacks agree as germs.
  Critical points and unequal dimensions are allowed. The local
  [partition identity](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCirclePartitionHessian.lean)
  keeps the derivatives of the weights in every summand.

## Reconciliation and checks

The reviewer upheld the decision after comparing the eight earlier
reviews here and [the checkpoint](../../BranchPause.md). This relaxes
the ambient vanishing condition in [LiftedTests](LiftedTests.md) and
accounts for the product derivatives in [Partition](Partition.md).
The reviewer wrote only a separate client. It compares the two combined
totals using a common map and one-sided agreement on the free locus.
It also uses two ambient dimensions and one support condition to
recover both Hessians with the very same test and partition. The lead
strictly checked the identical copy with exit zero,
`.research/independent/<sha256>/IndependentSZ92.lean`, SHA-256
`01096a5cf51942432a58da7b09d1713e647879416cd05a8aac4000cdc6769535`.

The reviewed tree is the tree of `3201669f`. SZ92Representatives
attempt 1 passed from `handoff-base` on source digest
`51537a2f44d141ad0258f54f4bf33675d4ff628d3b2150929d1ec214d0e812f4`.
All 46 affected modules and 46 clients passed strict checks and the
clients import together. Of 3,108 declarations audited in 198 modules,
1,377 were private. Only `Quot.sound`, `Classical.choice` and
`propext` occurred.

The construction of ordinary quotient tests and their representatives,
the relation with bidegree, the identification of the ordinary currents
and the exclusion of residual mass remain open. Keep the earlier limits
on the level derivative, isolated power charts and zero dimensional case.
The two textual issues on pp. 6 and 8 remain open. This decision does
not cover all of (3.4), (3.16), Sun–Zhang 3.1 or 3.10 or Xu–Zhang
1.2–1.5.
