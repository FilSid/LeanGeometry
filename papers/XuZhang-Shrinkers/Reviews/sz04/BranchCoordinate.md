# Ordinary coordinates at exceptional stabilizers

## Source expectation

The independent reviewer read [the original passages](Ratio.md#expectation-from-the-sources)
before disclosure, with matching digests. Use the effective perturbed
circle and its normalized Hamiltonian on each nonempty regular level.
In (3.3)–(3.4) the coefficient $1-1/r$ uses the generic order on
the branch, even at points with larger stabilizer. The normal power
$w=z^r$ gives the singular term $-(1-1/r)\log |w|^2$ in the logarithm
of the ordinary volume. Hence the Ricci current contributes
$+2\pi(1-1/r)$ times ordinary integration on the branch with complex
orientation. This needs the appropriate measure on the branch.
Ambient volume zero alone would not suffice.

## Initial judgment

The five modules and their tests in tree
`5637e1234956181edf606536f5b3f8eaa1138961` over `a3994a11` concern
a single quotient chart.

- [Exceptional lifts](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchExceptional.lean)
  form a null set in tangent parameters. Their images in the ordinary
  coordinate also have measure zero when the coordinate on the lifts
  is differentiable there.
- [The restricted pieces](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchRestriction.lean)
  project bijectively to the generic stratum in the open subset. In
  the ordinary coordinate their image thus agrees almost everywhere
  with the entire parameter domain.
- [The top form](../../../../LeanGeometry/Bridges/Kahler/TangentHolomorphicPullback.lean)
  transforms by the absolute real determinant even at a critical point.
  The [change of variables](../../../../LeanGeometry/Bridges/Kahler/TangentChangeOfVariablesAE.lean)
  gives integrability on the whole parameter domain as well as the
  integral. The [sum](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchCoordinate.lean)
  requires one compatible coordinate near the relevant support on
  each branch. It retains the generic coefficient.

The initial judgment accepts this conditional local conclusion. The
reviewer also checked the degree calculation by hand for weights
$(6,2,1)$. On the branch with parameter $a^3$ the stabilizer order is
two off the origin and six there. The three sheets give
$3(2-1)/6=1/2$. This illustration is separate from the Lean tests.

## Reconciliation and checks

The reviewer upheld the decision after comparing all twelve prior
reviews and [the checkpoint](../../BranchPause.md). This covers
nonlinear parameters and the nullity question in [BranchPartition](BranchPartition.md)
for the given coordinates. Vanishing is needed only for the tangential
density on the relevant branch off the coordinate domain. Keep the
conditions on pullbacks and products in [Representatives](Representatives.md),
the local restrictions on the level derivative and isolated power
charts, and the separate case of a zero dimensional reduction.

The independent client connects the lifted logarithmic integral for
the full product to the ordinary coordinate integrals. It verifies
nullity of each exceptional image and integrability with the very
same choices, and restores the factor $2\pi$. The axiom print for
`independentSZ96` gave precisely the three standard axioms.
The lead checked the identical copy with strict exit zero,
`.research/independent/<sha256>/IndependentSZ96.lean`, SHA-256
`fbd5e1a81bb580effa1a98d9812cd0acb18f4bd2d73e93d4368adea992f78555`.

The reviewed tree is the tree of `53f80525`. SZ96Coordinate attempt 1
passed from `handoff-base` on source digest
`c7b2ed0b1ecbd835664c83ce2f41f8a98d9303891ce071ce8ca45eefb81be776`.
All 65 affected modules and 65 clients passed strict checks and these
clients import together. The twelve previous independent clients
passed again. Of 3,477 declarations audited in 224 modules, 1,549
were private. Only `Quot.sound`, `Classical.choice` and `propext`
occurred.

The statement does not produce ordinary coordinates at every point
or establish absence of currents supported on deeper strata. General
quotient tests, global components and gluing remain open, as do the
textual issues on pp. 6 and 8. This judgment does not establish
(3.4), (3.16), Sun–Zhang 3.1 or 3.10 or Xu–Zhang 1.2–1.5.
