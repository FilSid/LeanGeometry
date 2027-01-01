# Choice of partition on the ordinary branch

## Source expectation

Before disclosure the reviewer read [the same passages](Ratio.md#expectation-from-the-sources),
with matching source digests. For (3.3)–(3.4) use the same effective
circle, normalized proper Hamiltonian, nonempty regular level, divisor
component, generic order $r$ and test. There is no positivity assumption
on the level. Integration along the ordinary divisor should be independent
of coordinates and partition. A holomorphic coordinate change contributes
the absolute real Jacobian, the squared modulus of the complex determinant.
The coefficient $2\pi(1-1/r)$ occurs once. In dimension one a point has
unit mass. The source does not prescribe a particular partition.

## Initial judgment

The five modules and tests in tree
`0c7fe30983cd4f03aaadf0c60e03ddfbbca033ec` over `d36aae32` prove
independence on one quotient chart for the stated pullbacks.

- The [union of power patches](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchOrder.lean)
  consists precisely of the points on the branch with the generic
  stabilizer order. At all remaining points the order is strictly larger.
- [Disjoint images downstairs](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchCover.lean)
  covering this locus yield a choice of representatives upstairs. Almost
  everywhere coverage follows from the power chart theorem with tangent
  Haar measure.
- The [partition](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchPartition.lean)
  can be chosen before the test. Each piece has its own power chart and
  complex linear tangent parameters. The change of variables preserves
  integrability and the integral on each piece. The series converges
  absolutely. Since $r>1$, cancellation of $1-1/r$ gives the equality of
  unweighted integrals for arbitrary pairs of such partitions. The
  normalized sum has coefficient $1-1/r$ with $2\pi$ kept outside.

## Reconciliation and checks

The reviewer upheld the judgment after comparing all eleven earlier
reviews and [the checkpoint](../../BranchPause.md). This removes the
fixed tangent parameters in [BranchPieces](BranchPieces.md). The
disjoint pieces used here serve a different purpose from the smooth
weights in [Partition](Partition.md). The restrictions on pullbacks,
products, changes of cover, the level derivative, isolated power charts
and the separate case of a zero dimensional quotient remain in force.

The independent test quantifies over the original families of charts,
linear coordinates and measurable sets and writes the tangential
derivative explicitly. One complex number works for all partitions,
with integrability and absolute convergence. The lead strictly checked
the identical copy with exit zero,
`.research/independent/<sha256>/IndependentSZ95.lean`, SHA-256
`831ab180bc88c34257d1992bff50baa3df6a66dc4981078d07d2c659c10fe94f`.

The reviewed tree is the tree of `d3bf4271`. SZ95Partition attempt 1
passed from `handoff-base` on source digest
`710fe72545ef4fe3ee419755a36ba293abddb6ab596e2b2319a698c940daa51b`.
All 60 affected modules and 60 tests passed strict checks and all
these tests import together. The eleven earlier independent clients
passed again. The audit covered 3,428 declarations, 1,515 private, in
219 modules. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The present conclusion concerns disjoint measurable pieces in one
chart. General nonlinear changes of parameters, gluing across quotient
charts, the full class of ordinary tests and absence of residual currents
remain open. Keep the textual questions on pp. 6 and 8 separate.
This judgment does not cover the full (3.4), (3.16), Sun–Zhang 3.1
or 3.10 or the four Xu–Zhang goals.
