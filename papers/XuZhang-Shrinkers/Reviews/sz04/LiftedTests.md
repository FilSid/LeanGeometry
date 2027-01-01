# Lifting a test represented by an ambient form

## Expectation before disclosure

The reviewer read the [two primary sources](Ratio.md#expectation-from-the-sources)
with the same digests and locations. Sun–Zhang (3.4) is an identity
of currents. The proof begins off the branch locus. The source does
not specify a model of tests. For the ordinary analytic space one
can use ambient representatives, provided that the pullback agrees
with the usual one on the free locus and is independent of the
representative. One needs the same test on both sides, in every pair
of charts of the same regular reduction. Support in a compact subset
of the common image should give support in its compact inverse image.
The differential may lose rank, so equality of supports is unnecessary.
Holomorphic pullback should respect the complex differential.

## Initial judgment

The five modules and registered clients over `ef532583` in
`1b77da76b3a6cb683257d4187dfc7c981399b789` establish the
[construction](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleLiftedTests.lean#L42)
for an ambient form $R$, a common coordinate map $P$ on the orbit
space and a compact set $K$ in the overlap. It suffices that the
coordinate map lift smoothly on one side. The finite group quotient
is proper on the chart domain. Pullback and extension by zero give
smooth tests with the asserted topological support on both lifts,
including over intersections. In complex dimension $m+1$ the two
comparisons use real degree $2m$, including $m=0$.

The input $R(Pb)=0$ outside $K$ is a condition on the whole ambient
tensor. Vanishing of its intrinsic pullback is weaker. For example,
on the plane $w_3=0$ in complex three-space the form
$dw_3\wedge d\bar w_3$ pulls back to zero.

## Reconciliation and checks

The reviewer compared all six earlier records and
[the checkpoint](../../BranchPause.md). The [separate comparisons](SeparateTerms.md)
now apply to the constructed pair. The isolated client checks support,
invariance and compatibility under differentiable changes of lift,
then expresses the first logarithmic pairing by the second smooth
Ricci integral plus $2\pi$ times the ramification sum, each normalized
by the corresponding chart order. The reviewer contributed only that
client. The lead checked the identical file separately with exit zero,
`.research/independent/<sha256>/IndependentSZ89.lean`, SHA-256
`4973e6d31fad32e58e8e4ad00b195f1dc86fdc4eb4471e0870ef0ca0da70a0ed`.

The first strict build exposed a missing namespace in a split test.
The reviewer checked that restoring it left the five modules unchanged.
The reviewed tree is the tree of `a363b5d9`. SZ89Lifts attempt 2 passed
from `handoff-base` on input
`0aa6ac574a414e58d60d1fce9cb6252794b3636e86b0135e66e214d9450ba524`.
All 35 modules and tests passed, including joint import of the tests.
The audit covered 2,985 declarations, 1,334 private, in 187 modules.
Only `Quot.sound`, `Classical.choice` and `propext` occurred.

Arbitrary intrinsic tests, independence of representatives, bidegree,
complex differential compatibility, gluing and identification of the
ordinary currents and their singular parts remain open. The restrictions
on the derivative and power chart, zero dimensional case and textual
issues in the previous review remain in force. The decision covers no
global or paper endpoint.
