# Complementary test forms and fiber counts

## Expectation before the candidate

A new reviewer independently read Sun–Zhang v2, pp. 5–12, and Xu–Zhang,
lines 259–303, 539–552 and 778–784, in the [same versions](Ratio.md#expectation-from-the-sources).
Fix a proper Hamiltonian $u$ bounded below for the perturbed rational circle.
With $\eta=J\nabla u$, equation (3.2) gives $J\eta F=-2z$ in (3.13)–(3.15).
Integrating (3.11) alone would leave an undetermined term. For every
regular level in the image the reviewer expected
$$
\langle\operatorname{Ric}(\omega_z),\varphi\rangle
= 2\pi\sum_D(1-1/r_D)\int_D\varphi
+\int_{X_z}(\omega_z-z\dot\omega_z)\wedge\varphi
+\int_{X_z}P_z\,i\partial\bar\partial\varphi ,
$$
where $P_z$ descends from $-f+\log|\nabla u|^2$ and $r_D$ is generic.
In complex dimension $m+1$ the test is any compactly supported smooth
$(m,m)$ form. There is no closedness, positivity or separability
condition. No restriction to positive levels or nonnegative Ricci
curvature is available.

For a finite cover of degree $a$, the sum of the smooth Ricci term
and $2\pi$ times the ramification current upstairs must be pushed
forward and divided by $a$. The singular quotient requires a definition
of tests and extension of the current. In a partition of unity the
derivatives of the cutoffs cancel only after summation. The intended
application is (3.16) for the same family, followed by Sun–Zhang 3.1
and 3.10 and the corresponding fibration and splitting arguments.

## First judgment

The six new modules of tree `ad5e3ac81627bbd9176a05372de7eb91522e8b6f`
over `1409d4fe` passed independent review for their local statements.
The reviewer checked the normalization $d^c f=-df\circ J/2$, the
factor $1/(2!k!)$ in the alternating sum and the finite real basis
expansion. On the first lift the two potentials give the same integrable
pairing with the complex Hessian of any compactly supported complex-valued
real $k$-form. In particular the [test](../../../../test/LeanGeometryTests/ShrinkerCircleRamificationTestForm.lean)
allows all complementary forms, without invariance assumptions.

Intersections and extra stabilizers are null for intrinsic Haar measure
on each hyperplane. Changes on that exceptional set preserve the slice
integrals even without continuity of the modified test. The fiber in
the full invariant domain is one orbit, so at generic points
$(r-1)\#\mathrm{fiber}/|H|=1-1/r$.

## Reconciliation and evidence

The reviewer then consulted [SZ81](RegularReduction.md), [SZ83](Ratio.md),
[the earlier checkpoint](../../BranchPause.md) and the judgments on
SZ57–80 and retained the first judgment. The reviewer wrote an isolated
client and did not participate in the proofs or integration. It checks
that the log difference pairs to zero and that the actual counting
weight gives $1-1/r$ times the original tangential integral even after
the exceptional changes. The lead checked the final isolated client
after the reviewer qualified the measure name and removed a redundant
tactic. Its SHA-256 is
`50ddb592dff588a4169c796ff90eb20c6bbbe5b7d08d2fdb2939bd56f3c2940d`
under `.research/independent/<sha256>/IndependentSZ84.lean`.

The staged tree is the tree of `a61d4d5d`. SZ84Forms attempt 1 passed
on source digest `8d7a8ab680999a83d0a9487985d04dfc4061612a757f3a50f79cd00496bde6c7`.
The cumulative check from `handoff-base` covered 12 modules and 12 tests.
The audit of 164 modules counted 2,732 declarations, 1,169 private,
with only `Quot.sound`, `Classical.choice` and `propext`.

Both potentials are evaluated using the same projection. The result
leaves open the full Ricci pairing with the divisor, change of cover,
pushforward, absence of residual currents and global gluing. Keep the
isolation hypothesis for a power chart, the restriction for level
derivatives and the separate zero dimensional case. No correction of
the codimension on p. 6 or gradient sign on p. 8 was adopted.
Neither the global formulas nor the paper endpoints are certified.
