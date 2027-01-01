# Ordinary integration in several coordinates on each branch

## Source expectation

Before disclosure the reviewer read [the same source passages](Ratio.md#expectation-from-the-sources)
in the same versions, with matching digests. For (3.3)–(3.4) keep the
normalized Hamiltonian and effective circle on the same nonempty regular
level. On one branch use its generic stabilizer order throughout. An
ordinary integral must count overlaps once, transform the test by the
tangential Jacobian once and be independent of admissible coordinates.
The source does not prescribe an algorithm for choosing the patches.
With the complex orientation the Ricci term is $+2\pi(1-1/r)$ times
ordinary integration along that branch.

## Initial judgment

The reviewer checked the six modules and their tests in tree
`b62664a32337882a26e9f249152d23b90b2224cf` over `aeefe844`. The
sole change since `1636f0e6` was the explicit import of
`ShrinkerCircleBranchOrder` for separate compilation.

- [Power chart parameters](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCirclePowerParameters.lean)
  give an inverse coordinate and a differentiable representative on the
  parameter domain. [Forward differentiability](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCirclePowerPullback.lean)
  holds at every lift above the chart source. The choice of coordinates
  can precede the test for a fixed ambient target.
- [Ordinary partitions](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchCoordinatePartition.lean)
  may use overlapping open patches. The selected measurable pieces have
  disjoint images and must cover the generic order locus. Pulling them
  back gives an exact partition of the representatives. Points of larger
  order may be included. Their ordinary images have measure zero under
  the given hypotheses.
- The series of integrals converges absolutely. The same test gives
  the same unweighted integral for any two compatible partitions.
  Tangential Jacobians can vanish. The sum over hyperplanes retains the
  generic coefficients and includes the case of a point on a curve.

## Reconciliation and checks

The reviewer upheld the judgment after comparing the thirteen earlier
reviews and [the checkpoint](../../BranchPause.md). This extends
[BranchCoordinate](BranchCoordinate.md) beyond a single parameter
domain on a branch. The composite of the representative with each
inverse parametrization must be differentiable. The disjoint pieces
do not replace the smooth weights in [Partition](Partition.md).
The restrictions on the level derivative, isolated power patches
and zero dimensional reduction still apply.

The independent client imports the main module alone and verifies the
normalized integral of the logarithm of the full ramification product
against the complex Hessian. It checks the factor $2\pi$, the generic
orders, arbitrary compatible families, integrability and summability.
The lead strictly checked the identical copy with exit zero,
`.research/independent/<sha256>/IndependentSZ97.lean`, SHA-256
`d961e424d65f119574f9614892dc41d5690ff4e3220895c0f6da7206fd3b8b5b`.

The reviewed tree is the tree of `c2ccdf32`. SZ97Coordinates attempt 2
passed from `handoff-base` on source digest
`614eed4293869f8dc772f595205863191e30f1786c6ecf07538cf9389e8c53e4`.
All 70 affected modules and 70 clients passed strict checks and the
clients import together. The thirteen earlier independent clients also
passed. Of 3,539 declarations audited in 229 modules, 1,572 were
private. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The result concerns one quotient chart and tests given by ambient
pullback. Full ordinary tests and bidegrees, global components, gluing
and exclusion of residual currents remain open. Keep the two textual
questions on pp. 6 and 8 separate. This review does not establish
(3.4), (3.16), Sun–Zhang 3.1 or 3.10 or Xu–Zhang 1.2–1.5.
