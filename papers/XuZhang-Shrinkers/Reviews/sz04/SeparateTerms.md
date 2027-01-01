# The smooth and ramification terms under a change of chart

## Source expectation

A fresh reviewer read [the primary sources](Ratio.md#expectation-from-the-sources)
in the same editions and passages, with matching digests. In Sun–Zhang
(3.2)–(3.16) keep the same effective circle, proper bounded below
Hamiltonian, regular reduction, metric, associated line bundle and
descended functions. For the normalization of (3.2) the derivative
term in (3.4) has coefficient $-z$. For each of two compatible finite
uniformizations let $A_i$ be the pushforward of the smooth Ricci form
and $B_i$ the pushforward of the ramification divisor, each divided by
its own generic degree. The expected relations are
$$
  A_1=A_2,\qquad B_1=B_2,\qquad
  A_i+2\pi B_i=\mathrm{Ric}(\omega_z),\qquad B_i=[D_z].
$$
Use every smooth compactly supported test of complementary bidegree
on the common image, including tests meeting the branch locus. A further
ramified cover need not preserve $B_i$. For the passage to (3.16) one
also needs the class of the level derivative and the positivity argument.

## Initial judgment

Over `6a84b589` the four modules and clients in tree
`c1399fdae54cd57aa5c78e9c8365f86bb879e5a3` establish the first two
equalities [on compatible lifts](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRamificationChange.lean#L81).
The actual transition law for the positive reduced determinant gives
the Ricci pullback on a neighborhood, even at a nonfree lift. Complex
orientation gives the absolute real Jacobian for the wedge with a
test. Change of variables on the free locus applies to the integrable
smooth term. The weak formula with $+2\pi$ times the full sum with
multiplicities $r-1$ holds without assuming the shrinker equation.
Subtracting the smooth terms and cancelling $2\pi$ compares the
ramification integrals without discarding mass on the branch locus.

## Reconciliation and checks

The reviewer compared the five earlier reviews here and
[the checkpoint](../../BranchPause.md). This resolves the separate
comparisons left open in [ChangeOfCover](ChangeOfCover.md).
The reviewer wrote only an isolated independent client at unit soliton
scale. It connects the height expression on one chart to the reduced
Ricci form on the other, with the actual level derivative near the center,
integrability on both charts, the ramification sums and generic fiber
counting. The lead checked the unchanged copy at
`.research/independent/<sha256>/IndependentSZ88.lean` with exit zero,
SHA-256 `8c7e5d1aeebe4fb9622df96e4a620318a567984670ab0b11cddb3880487bbc54`.

The reviewed tree is the tree of `5f78f98c`. SZ88Slices attempt 1 passed
from `handoff-base` on input
`72cd4c9f98dc27571f48ff1a9f2802d2ee21a48d899bb49f564117c741e8a8f1`.
The strict check covered 30 modules and 30 tests. All 30 tests import
together. Of 2,959 audited declarations in 182 modules, 1,314 were
private. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The last two equalities above remain open. They require ordinary quotient
tests, identification of the integrals downstairs, gluing with control
of cutoff derivatives and exclusion of any residual current on deeper
strata. Keep the domain of the level derivative, the isolation in a
power chart and the separate zero dimensional case. The textual issues
on pp. 6 and 8 are unchanged. This verdict does not establish (3.4)
in full, (3.16), Sun–Zhang 3.1 or 3.10, or any Xu–Zhang endpoint.
