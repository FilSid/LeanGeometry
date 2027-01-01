# A finite partition on the orbit space

## Expectation before disclosure

The fresh reviewer read [the same editions and passages](Ratio.md#expectation-from-the-sources),
with matching digests. Sun–Zhang (3.2)–(3.16) requires the same effective
circle and normalized Hamiltonian throughout each nonempty regular
reduction. In positive complex dimension one tests (3.4) on every
compactly supported smooth form of complementary bidegree. For local
integration the same partition of unity must be valid both on the
ambient space and on each divisor. Its sum should be one pointwise on
the support, including at the branch locus. If the formula acts on
derivatives of the test, differentiation applies to the whole product.
The desired coefficient of each divisor is $2\pi(1-1/r)$ for the
generic stabilizer order $r$ on that component.

## Initial judgment

The reviewer accepted the six modules and tests in tree
`3ba2d74fbac2e766b5c748c3623d75330f0a9017` over `50ca5a5e` for the
[finite partition and comparison](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCirclePartition.lean).
A product over the finite group gives an invariant cutoff equal to one
near an orbit. Choose a finite subcover of the compact quotient and divide
each cutoff by the positive sum. The functions lift smoothly in every
chart and sum to one everywhere. They can be chosen before the fields.

Given compatible smooth fields of complementary degree, multiplication
by a common weight produces genuine compactly supported tests. Finite
additivity uses integrability on the chart and on each reflecting
hyperplane. Two partitions are compared using the products of their
weights, supported in the corresponding compact intersections. Both
normalized totals agree separately. The smooth term uses the oriented
complex frame. The ramification term includes the full arrangement
and the upstairs multiplicities. The combined expression restores $2\pi$.

## Reconciliation and checks

After comparing the seven earlier reviews and
[the checkpoint](../../BranchPause.md), the reviewer upheld the decision.
The reviewer wrote only an isolated client. It starts at an actual compact
regular level, chooses the partition, constructs tests for compatible
fields and compares the pair of sums to another finite presentation.
The lead checked the identical copy separately with exit zero at
`.research/independent/<sha256>/IndependentSZ90.lean`, SHA-256
`ee80dff2021eaf125df746133c3cfd54cd3b151ad51072b06c2cdc79e5d80121`.

After splitting the draft, the normalization lemma needed a direct
import of `Mathlib.Algebra.BigOperators.Field`. The reviewer checked
the one-line change. The reviewed tree is the tree of `66eaa52f`.
SZ91Partition attempt 2 passed from `handoff-base` on input
`ff28024e75974be0b3344c49440d375eda6338a1b7436fa84e37360af903f919`.
All 41 modules and 41 registered tests passed. The tests import together.
The transitive audit of 193 modules covered 3,074 declarations, 1,373
private. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The comparison takes place after local pairing. Smoothness in the
uniformizing charts need not imply smoothness in ordinary quotient
coordinates. Intrinsic representatives, complex differentials,
identification of the ordinary Ricci current and divisor integrals, and
the absence of residual mass on deeper strata require further work.
Keep the earlier restrictions on the derivative, power charts and zero
dimensional reduction, and the source issues on pp. 6 and 8. Neither
the full current equality nor any paper endpoint has been certified.
