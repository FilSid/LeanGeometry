# Overlap of two quotient charts

## Expectation from the sources

Before seeing the candidate or earlier reviews, a new reviewer read
Sun–Zhang v2 of March 10, 2025, pp. 5–12, (3.2)–(3.16), and the Xu–Zhang
manuscript, lines 259–303, 539–552 and 778–784. The SHA-256 sums are
`9c1819291ef306dd40064316e616e7fe02cc0aa40d1a7b34b384b7947ecef069`
and `0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf`,
respectively. No correction was adopted.

For the same normalized noncompact shrinker, let the effective isometric
Hamiltonian circle come from the rational perturbation, with generator
$\eta=J\nabla u$. The original soliton field need not be periodic.
Use each regular level of the proper Hamiltonian, with no Ricci sign
condition. On an ordinary free chart the two volume densities differ
by the squared absolute value of a holomorphic unit. Thus the change
of logarithm is pluriharmonic. The reduced form, its level derivative
and the correction must refer to the same level. The normalization
removes the constant. Compatibility must persist with finite stabilizers
and on overlaps. In the ordinary current the coefficient along a divisor
is $+2\pi(1-1/r)$ for its generic order $r$. Density of the free locus
does not suffice for the assertion about currents.

## First judgment

The independent reviewer accepted the local assertions in tree
`76c6188d102165450297b9c874d36d7f25d6d8a4`, now commit `9589af05`.
The charts use the same form, Hamiltonian, generator and level, and the
circle acts holomorphically and preserves the form. The ambient space
is Hausdorff and the quotient has positive complex dimension. The
stabilizers of the two chart centers need not coincide.

The [ratio](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRamificationRatio.lean#L39)
is uniquely determined by continuity and density on the open overlap.
It is positive there, including at intersections. Its pullback locally
has the form $|h|^2$ for a holomorphic unit, which may change from point
to point. The ratios satisfy the multiplicative law on triple overlaps.
The [weak equality](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRamificationRatio.lean#L141)
allows every compactly supported real $C^2$ test on the first chart whose
support projects into the second. Both pairings in arbitrary constant
directions are integrable. Equality of logarithms is needed only almost
everywhere. The proof does not use a value of the logarithm at zero.

## Comparison after the first judgment

The reviewer then compared [SZ81](RegularReduction.md), SZ57–69,
SZ71–80 and SZ75. The judgment stands. The reviewer contributed only an
isolated client. It checks agreement of zero sets, the logarithmic
triple law and the weak Ricci formula with the second density pulled
back by the first chart. The smooth height term and the full cover
term with multiplicities $r-1$ belong to the first chart. Replacing the
height by the actual level derivative still requires shrinking the chart.

The lead checked the unchanged independent client with
`scripts/research.py check` on that tree, separately from the batch.
Its local path is `.research/independent/<sha256>/IndependentSZ83.lean`
with SHA-256 `06bdb97a8f2e867fd5bc2cfa9aa103aa56151e072e15c7e70f2fd136aaafff37`.
SZ83Ratio attempt 1 used the pending tree over `2ee65053` with source digest
`ad91d1c2abf40fcd35b7c388c197cc811e17927db930f76e950ccd7be0d79da6`.
Six modules and six clients passed. The audit of 157 modules covered
2,638 declarations, 1,123 private, with only `Quot.sound`,
`Classical.choice` and `propext`.

The two integrals still use one cover. Comparison on different covers
requires complementary test forms, a change of variables, degree
normalization, pushforward, identification with the ordinary current
and exclusion of residual terms. The isolated power chart requires its
isolation hypothesis. Zero dimensional reduction is separate. The
codimension on p. 6 and gradient signs on p. 8 remain open textual
issues. Neither (3.16) nor the applications in either paper are settled.
