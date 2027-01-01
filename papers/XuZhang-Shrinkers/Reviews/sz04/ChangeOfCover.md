# Change of cover on an overlap

## Source expectation

The independent reviewer read the [specified passages and editions](Ratio.md#expectation-from-the-sources)
of Sun–Zhang and Xu–Zhang before seeing the candidate. In (3.2)–(3.16)
one must use the same normalized Hamiltonian, perturbed circle and
nonempty regular level throughout. No positivity of the level or sign
of the Ricci curvature may be imposed. On the ordinary quotient the
Ricci identity is tested on all compactly supported smooth forms of
complementary bidegree. Each finite cover contributes its integral
divided by its generic degree. A comparison on a refinement must
respect both supports and multiplicities. An upstairs divisor of
multiplicity $r-1$ should contribute $1-1/r$ on the quotient. This
requires a pushforward calculation on the divisor. In gluing by a
partition of unity one must also account for derivatives of the cutoffs.

## Initial judgment

The seven modules and their registered clients in
`5cb21bc1bcb5ae720ccc341af87cc3152749e2f9` over `2dfd50ad` give the
[local equality](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleChangeOfCover.lean)
for two lifts of a compatible test. In complex dimension $m+1$ the
tests are compactly supported smooth complex-valued real $2m$-forms.
They are invariant under the respective chart groups and agree under
local changes of lift. These conditions follow for two smooth compactly
supported pullbacks of the same ambient form along differentiable maps.
The chart group orders need not agree.

On the free locus one uses the real Jacobian on one sheet, all its
translates and a countable disjoint decomposition. Only an integrable
logarithmic density times the test Hessian is restricted to that
locus. This leaves the mass of the distributional derivative on the
divisor intact. The general change of variables assumes integrability.
The logarithmic application proves it.

## Comparison and verification

The reviewer upheld the judgment after comparing [the previous formula](LiftedRicci.md),
the other three reviews here, [the checkpoint](../../BranchPause.md)
and earlier judgments on SZ49–80. The reviewer wrote only an isolated
client. It compares the full smooth height expression plus the weighted
hyperplane integrals on each cover, with factor $2\pi$ and each chart's
own degree. It starts from two pullbacks and uses no equality of pairings
or degrees. The lead checked the identical file separately with exit zero,
`.research/independent/<sha256>/IndependentSZ87.lean`, SHA-256
`9a425bebde285f451a7785d629489ea38eb4455addba5a735f472094c4eae4f1`.

The reviewed tree is the tree of `9a5d093c`. SZ87Cover attempt 1 passed
from `handoff-base` on source digest
`c5a7f66b4cb5444eb4391c6ea2856bb26b51c7e023169c98934cdde8cee360b6`.
The 26 modules and 26 tests passed strict checks. The 26 tests also
import together. The audit covered 2,919 declarations, 1,284 private,
in 178 modules. Only `Quot.sound`, `Classical.choice` and `propext`
occurred.

The two terms have yet to be compared separately. Construction of tests,
support control, identification of the ordinary Ricci current and divisor
integrals, global gluing and exclusion of residual currents remain open.
Keep the domain restriction for the actual level derivative and the
isolation hypothesis for a single power chart. Zero dimensional reduction
is separate. The issues on pp. 6 and 8 remain unresolved. The decision
does not cover (3.4) in full, (3.16), Sun–Zhang 3.1 or 3.10, or any
of the Xu–Zhang endpoints.
