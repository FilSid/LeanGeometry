# The finite weak Ricci formula on a regular level

## Source expectation

The reviewer first read [the cited passages](Ratio.md#expectation-from-the-sources)
in the same versions and confirmed both file digests. Keep the effective
Hamiltonian circle and the normalization (3.2) fixed before choosing a
regular level. In (3.4) the smooth term at unit scale is
$\omega_z-z\partial_z\omega_z+i\partial\bar\partial(\log|\nabla u|^2-f)$.
The derivative is taken in the actual family. In the convention for real
Chern forms it gives the orbit line curvature, multiplied by $N$ for the
$N$th power. A divisor of generic order $r$ contributes
$+2\pi(1-1/r)$ times ordinary integration. The level need not be positive,
rational or free. Keep the same orbit quotient in (3.16).

## Initial judgment

The candidate is tree `0c5f3a394d035a8c069684844db504a43e63269f` over `40fce9c7`.
The [finite formula](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleFiniteRicciFormula.lean)
chooses a continuous quotient correction, an exponent for all
stabilizers on the level, a finite partition with restricted charts
and ordinary coordinates, then the test representatives. The
[partition](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRegularPartition.lean)
retains the derivative throughout each chart. The
[smooth integral](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleReductionPairing.lean)
uses the soliton scale, the actual level derivative and the descended
correction. The [powered norm](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrbitLinePowerCurvature.lean)
is computed in the trivialization of the orbit line power.

The [comparison](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleLocalRepresentatives.lean)
allows distinct target spaces. The terms agree separately when the
pullbacks agree over the free locus. The
[factorization criterion](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleLocalFactorization.lean)
only tests the forms on the tangent images. The earlier predicate
`DifferentiableInBranchCoordinates` now exposes its definition to
ordinary imports. Its content is unchanged.

The reviewer accepted the local statement, including the positive
factor and the distinction between the full chart order and the
generic order. The fixed action theorem applies at any compact regular
level. The existence theorem fixes the target type externally. One
can choose the action first and use the fixed action theorem again
with another target. The interval of small positive values guarantees
nonempty examples.

## Reconciliation and checks

After comparing all fifteen earlier reviews with [the checkpoint](../../BranchPause.md),
the reviewer upheld this judgment. This extends [the common ambient
case](WeightedBranchIntegral.md) to local representatives. It preserves
the chart order normalization, the generic stabilizer coefficient and
the full weighted test in the Hessian. Agreement on the free overlaps
is needed in the comparison theorem. The isolated power calculation
still requires an isolated branch.

The independent client chooses the action before the level and the
test space, finds a nonzero weight at every orbit and uses the actual
line bundle norm for the same exponent and charts. It compares the
three pairings under a change of local representatives. The reviewer
replaced one local instance binding with an ordinary binding after
a style diagnostic.
The lead verified the identical copy with exit zero,
`.research/independent/<sha256>/IndependentSZ99.lean`, SHA-256
`2922be5218278599886bc903bc0ce9406227436458694b835b3beec14c4baf44`.

The source tree is that of `873bc2e1`. SZ99Level attempt 1 passed
from `handoff-base` on source digest
`ca8671e308937e44a4ae603debace8fde04fa5d3481667b86c17076b91845e14`.
All 86 affected modules and 86 registered clients passed strict checks.
The clients import together. The fifteen earlier independent clients
also passed. The audit covered 4,966 declarations in 343 modules,
including 2,376 private declarations. Only `Quot.sound`,
`Classical.choice` and `propext` occurred.

The formulas concern positive transverse dimension. The level
derivative is proved on the restricted charts. No identification of a
whole regular interval with a single polarized pair is claimed. Arbitrary
local representatives need not give one global test. Ordinary tests of
the required bidegree on the normal quotient, the precise identification
of the Ricci current and its boundary, the rational Cartier interpretation,
the klt property and positivity in (3.16) remain open. No correction to
pp. 6 or 8 has been adopted. The result does not establish Sun–Zhang
3.1 or 3.10 or the four Xu–Zhang conclusions.
