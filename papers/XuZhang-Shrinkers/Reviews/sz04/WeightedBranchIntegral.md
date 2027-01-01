# Weighted integrals on two families of quotient charts

## Source expectation

Before disclosure the independent reviewer read [the cited passages](Ratio.md#expectation-from-the-sources)
in the same editions and checked the file digests. Keep the normalized
Hamiltonian, the effective action and a single regular level fixed.
For (3.3)–(3.4), a prime component of generic order $r$ contributes
$+2\pi(1-1/r)$ times ordinary integration. The order may jump at an
intersection. The formula must count overlaps once and differentiate
the entire weighted test. The choice of a finite partition on a compact
level is a means of computing the pairing.

## Initial judgment

The reviewer examined the eight modules and registered tests in
`519e627ecb10395feae93a51ff494fa540004107` relative to `7b1f9733`.
The [main result](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleWeightedBranchIntegral.lean)
allows two finite index sets, two families of charts, two subordinate
partitions of unity and different ordinary branch coordinates. It uses
one map $P$ and one ambient form $R$. The chain rule gives the required
compatibility on overlaps. The two ordinary branch sums agree, as do the
weak logarithmic pairings. The weak pairing is the sum of the smooth
Ricci term and $2\pi$ times the branch sum.

The weighted densities in the ordinary parameters are integrable on
the chosen pieces. Their integrals form an absolutely convergent series.
The factor $(r-1)/|H|$ on the cover gives $1-1/r$ downstairs. The
[intersection lemma](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchIntersections.lean)
proves strict increase of the stabilizer order on both incident branches.
The logarithmic density has the sign of the negative logarithm of the
volume. The complex Hessian includes the factor $1/2$ and acts on the
whole test, including the weight.

## Reconciliation and checks

The reviewer upheld this conditional conclusion after comparing the
fourteen previous reviews and [the checkpoint](../../BranchPause.md).
The [coordinate partitions](CoordinatePartition.md) can now be used
with the smooth weights in [Partition](Partition.md) even when the
two chart groups have different orders. The higher order images have
measure zero under the stated conditions. A current could still be
supported there. The actual level derivative requires suitably
restricted charts. The power chart calculation retains its isolation
condition. A point on a curve is included. A quotient of dimension
zero requires a separate argument.

The [registered client](../../../../test/LeanGeometryTests/ShrinkerCircleWeightedBranchIntegral.lean)
constructs both systems of test forms and ordinary coordinates. The
independent client starts from two arbitrary covers of a compact level,
chooses finite partitions and compares the weak and smooth terms across
the two systems. A second test checks absolute summability and the factor
$1/2$ for one hyperplane of generic order two. This test assumes those
data. It does not construct a nonzero example. After the reviewer closed
a finite sum side condition, the lead strictly checked the identical
copy with exit zero, `.research/independent/<sha256>/IndependentSZ98.lean`, SHA-256
`a413c6f8316adf4639773ee4bd6d3e92e4d4ce1b2aefac33a84d2b143fa4081f`.

The source tree is that of `408628c7`. SZ98Weighted attempt 1 passed
from `handoff-base` on digest
`63ca191974a756829158de5c1291629d4bcd45ff4430a3ed995e3fba9e50103f`.
All 78 affected modules and 78 registered tests passed strict checks.
The tests import together. The fourteen earlier independent clients
also passed. The audit covered 3,646 declarations in 238 modules,
including 1,639 private declarations. Only `Quot.sound`,
`Classical.choice` and `propext` occurred.

The comparison concerns positive transverse dimension. It leaves
ordinary test forms on the normal quotient, bidegrees, global prime
components and possible residual currents open. The two textual
questions on pp. 6 and 8 remain. The comparison alone does not
establish (3.4), (3.16), Sun–Zhang 3.1 or 3.10 or Xu–Zhang 1.2–1.5.
