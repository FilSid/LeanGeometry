# Ramification integrals on representatives of branch orbits

## Source expectation

Before disclosure the independent reviewer read [the same sources](Ratio.md#expectation-from-the-sources)
and recorded the same editions and passages. For (3.3)–(3.4) keep the
normalized proper Hamiltonian and the effective perturbed circle on the
same regular level. In a chart of order $N$, a reflecting hyperplane $H_i$
has pointwise stabilizer of order $r_i>1$. Its generic fiber has $N/r_i$
distinct points, although this number may drop on deeper strata. The
expected formula for the ordinary branch $B_i$ is
$N^{-1} q_* ((r_i-1)[H_i])=(1-1/r_i)[B_i]$. Transverse coordinates
have the form $(z,w)\mapsto(z^{r_i},w)$. For a point on a curve the
order is $N$. The ordinary current requires a change of variables with
no missing mass, including at intersections.

## Initial judgment

The five modules and their tests in tree
`5923b90017575d1c091f5a4e0dbe19429b27ad10` over `4deaffe4` establish a
local formula on measurable representatives.

- [The sets](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchSelector.lean)
  come from a countable cover by actual power charts. Each meets the
  orbit through almost every tangent point once. They are chosen before
  the invariant compactly supported test, which may meet intersections.
- [The number of group elements](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchIntegral.lean)
  carrying a point into the set is generically $r_i$. The full fiber over
  a selected point has $N/r_i$ elements. Each representative belongs to
  the branch, has the correct circle stabilizer and has ordinary power
  coordinates $(0,w)$ there.
- [Change of variables](../../../../LeanGeometry/Bridges/Kahler/FiniteLinearSelector.lean)
  and the absolute real Jacobian of the complex tangent action give
  $r_i\int f=N\int_S f$. This yields the factor $1-1/r_i$ for the
  branch integral, with $2\pi$ kept outside the pairing. Integrability
  follows for the test forms in the sum, including in tangent dimension
  zero.

## Reconciliation and checks

After checking the nine earlier reviews and [the checkpoint](../../BranchPause.md),
the reviewer upheld the initial judgment. The result supplies the local
degree factor left open in [LiftedRicci](LiftedRicci.md). It applies to
the invariant tests used in [SeparateTerms](SeparateTerms.md) and
[Representatives](Representatives.md). A null set on the hyperplane
alone does not exclude a current supported on deeper strata. Retain
the restrictions on power charts, the level derivative and a reduction
of dimension zero. A point on a curve is covered here.

The independent client starts from a regular value and an effective
holomorphic Hamiltonian circle action. It obtains one chart and tests
uniqueness, membership, order, the full fiber count, power coordinates,
integrability and the sum with $2\pi$. The lead strictly checked the
identical copy with exit zero,
`.research/independent/<sha256>/IndependentSZ93.lean`, SHA-256
`adfbba87186daeba551c80be6259f491f89c6482216fc54cfa01f0ac5323bf50`.

The reviewed tree is the tree of `4fbc76e5`. SZ93Branch attempt 1
passed from `handoff-base` on source digest
`104533cad4827e063dc7783ba235a5db73be8dcb7a3761c6907fb95d576090cd`.
All 51 affected modules and 51 test modules passed strict checks and
the test modules import together. The nine previous independent
clients also passed on this revision. Of 3,218 declarations audited in
205 modules, 1,443 were private. Only `Quot.sound`, `Classical.choice`
and `propext` occurred.

The integral is still over representatives in tangent coordinates on
the cover. The identification with integration on the smooth part of
the ordinary divisor, null sets downstairs, the global prime components
and absence of residual mass remain open. The two textual issues on
pp. 6 and 8 also remain open. This review does not establish (3.4),
Lemma 3.4, (3.16), Sun–Zhang 3.1 or 3.10 or Xu–Zhang 1.2–1.5.
