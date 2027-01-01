# Integration in ordinary power charts

## Source expectation

The reviewer first read [the source passages](Ratio.md#expectation-from-the-sources),
with matching SHA-256 sums. At a general point of a branch in (3.3)–(3.4),
the local model $(z,w)\mapsto(z^r,w)$ restricts to the identity in
tangential coordinates. The pullback of the test to the branch has no
factor of $r$. The contribution to the Ricci current is $+2\pi(1-1/r)$
times its integral, with the complex orientation. For a normalized
integral of one this gives $\pi$ and $4\pi/3$ at orders two and three.
A point on a curve has unit mass. Keep the same effective action,
proper normalized Hamiltonian, regular level, branch order and test.
There is no positivity condition on the level. Distinguish this branch
from the critical values of the later Fano fibration.

## Initial judgment

The reviewer checked tree `74b7ac4d9e5d1db76373c03204d71c10803d1c11`
against `80634e56`, including the sole change since `548569de`, an
explicit import of `FDeriv.Congr` needed when compiling separately.
Four new and two revised modules and their clients give a local
formula for a single circle quotient chart.

- [Inverse power charts](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchParameters.lean)
  parametrize the actual ordinary branch patches. The
  [measurable pieces](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchSelector.lean)
  can be fixed before choosing the test. Their union projects bijectively
  to the part of the branch seen in all power charts. Almost everywhere
  coverage concerns tangent volume.
- [The density](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchPieces.lean)
  differentiates the composite with the inverse chart on the tangent
  parameter space. Equality of germs gives the chain rule there. This
  uses differentiability on the lift, including at points of ramification.
- Each piece is integrable and the series of integrals converges absolutely.
  The argument of [BranchIntegral](BranchIntegral.md) applies to every
  such family. The factor is still $1-1/r$. The
  [registered test](../../../../test/LeanGeometryTests/ShrinkerCircleBranchPieces.lean)
  constructs a lifted test using the support of the pullback.

## Reconciliation and checks

After comparing the ten earlier reviews and [the checkpoint](../../BranchPause.md)
the reviewer upheld the initial judgment. The inverse chart and its
tangent derivative supply the step left open in [BranchIntegral](BranchIntegral.md)
on the isolated power patches. The orientation, degree and overlap
conditions of [SeparateTerms](SeparateTerms.md) are preserved. Retain
the hypotheses of [Representatives](Representatives.md) on pullbacks
and the product rule. The chart restrictions on the level derivative
and the separate case of a zero dimensional reduction still apply.

The independent client chooses the pieces before the representative
and checks their orders, the bijection, the derivative in inverse
coordinates, integrability, absolute convergence, the sum with $2\pi$
and point integration. The lead strictly checked the identical copy
with exit zero, `.research/independent/<sha256>/IndependentSZ94.lean`,
SHA-256 `357d3484ed3c184f83ddbd1880888b8b443c90d0821a79d3dd69a4b35d5fa773`.

The reviewed tree is the tree of `c0cc73ff`. SZ94Pieces attempt 2
passed from `handoff-base` on source digest
`f07e28448724af44dca006db6bcf5c1c2123982d0b4b04aa17c530f32793c272`.
The 55 affected modules and 55 registered tests passed strict checks.
These tests import together. All ten earlier independent clients passed
again. Of 3,354 declarations audited in 214 modules, 1,480 were private.
Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The formula requires an ambient representative with the indicated lift.
Ordinary tests on the singular quotient, bidegrees, identification and
gluing of prime components, absence of residual currents and the textual
issues on pp. 6 and 8 remain open. The decision does not establish all
of (3.4), (3.16), Sun–Zhang 3.1 or 3.10 or Xu–Zhang 1.2–1.5.
