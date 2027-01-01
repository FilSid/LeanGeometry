# Cutoffs over free orbits and ordinary branch charts

## Source expectation

The independent reviewer first read [the cited passages](Ratio.md#expectation-from-the-sources)
in the same versions and verified the file digests. Keep the circle
and its normalized Hamiltonian on a single regular level. For (3.3)–(3.7)
the ambient measure and each divisor measure require separate arguments.
A generic order $r$ gives $+2\pi(1-1/r)$ times ordinary integration.
In particular a finite stabilizer at an isolated point need not give
a divisor. Almost everywhere agreement on the free locus alone cannot
exclude a distribution on the complement.

## Initial judgment

The reviewer checked tree `4a75e3271aae2a4c7ffe6a8d44121f865fc53003` over `5d809a41`.
Let $W$ be the [union](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrdinaryOrbitSet.lean)
of free chart images and sources of ordinary power charts for reflecting
hyperplanes. Given a countable cover, the
[cutoff theorem](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrdinaryCutoffs.lean)
chooses one sequence of functions with smooth lifts, before any chart
and any test. They take values in $[0,1]$ and vanish outside compact
subsets of $W$. These subsets need not increase. Each point of $W$ has
weight one eventually. The multiplied tests retain their original
support bound.

The smooth pairing converges by almost everywhere freeness. The
ramification pairing uses a separate almost everywhere result in each
hyperplane, transferred to tangential parameters. In both arguments
the uncut integrable density bounds the absolute values of the new
integrands. The identity for all lifted tests in
[NormalizedRicci](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleNormalizedRicci.lean)
then gives the limit of the logarithmic term, including the derivatives
of the cutoff. There is no uniform bound on these derivatives in the proof.

## Reconciliation and checks

The reviewer upheld the conclusion after reading the sixteen previous
reviews and [the checkpoint](../../BranchPause.md). In particular the
argument uses the earlier identity on the entire lift and both measures.
No contribution to these pairings is lost outside $W$. The order of
each chart and the generic order on each branch are unchanged.
The support, isolation and restriction conditions in the earlier
results still apply. The two local systems need compatible pullbacks
to represent one test. The textual issues on pp. 6 and 8 remain open.

The [registered application](../../../../test/LeanGeometryTests/ShrinkerCircleOrdinaryCutoffs.lean)
takes the finite formula at a regular level and computes the limit
for a common ambient representative. The independent client uses the
same cutoffs for two families of charts. It extends a comparison of the
weak term with the smooth and branch terms by uniqueness of limits.
The lead strictly checked the identical copy with exit zero,
`.research/independent/<sha256>/IndependentSZ100.lean`, SHA-256
`470655670c58c026a31541c52639889e2f9d5c61f6e33006e16cce172d5624e3`.

The source tree is that of `6b8e5aa9`. SZ100Cutoffs attempt 1 passed
from `handoff-base` on source digest
`24a2da2e3ee068860a6c9a09657fc026b59131bb98f4b8ff1240efe9c32b8da7`.
All 94 affected modules and 94 registered clients passed strict checks.
The clients import together. The sixteen earlier independent clients
also passed. The audit covered 5,045 declarations in 351 modules,
including 2,434 private declarations. Only `Quot.sound`,
`Classical.choice` and `propext` occurred.

These limits apply to the three specified pairings and their finite
sums in positive transverse dimension. They do not prove uniqueness of
arbitrary distributional extensions. Smoothness of a lift does not give
smoothness in ordinary branch coordinates. Ordinary tests of the correct
bidegree, the global components and the identification of the usual
Ricci current still require proof. Keep the questions on pp. 6 and 8
separate. Further work is required for (3.4), (3.16), Sun–Zhang 3.1 and 3.10
and the Xu–Zhang conclusions.
