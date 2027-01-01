# The differential of the finite orbit map

## Source expectation

The independent reviewer first read [the indicated passages](Ratio.md#expectation-from-the-sources).
For a nonempty regular level of the fixed normalized Hamiltonian, keep
the same circle and allow finite stabilizers. No Ricci sign or positivity
of the level is required. The regular level, free orbits and smooth
points of the quotient have different meanings. The free transverse
coordinates should give full rank on a local slice. The formulas with
a level derivative require common coordinates in a neighborhood of the
level. The condition on the derivative of the angular coordinate along
the circle still allows the addition of a function of the level.

At an axis for weights $(1,r)$ the transverse power map has zero
differential at the origin when $r>1$. Its quotient curve is smooth.
A test equal to one there detects a positive point mass of
$2\pi(1-1/r)$. Weights $(1,1,r)$ can give an isolated singularity
without a divisor. In quotient dimension $m$ the full current formula
requires compactly supported tests of bidegree $(m-1,m-1)$, with
dimension zero treated separately. The specific polynomial realization
is an auxiliary construction.

## Initial judgment

On tree `e464b0e3097d75fcb9b986f4bf147d196bbe590b` over `dc117411` the reviewer
accepted the [kernel calculation](../../../../LeanGeometry/Geometry/Complex/OrbitMomentKernel.lean)
for arbitrary finite linear groups. At a point $x$ the kernel of the
differential is precisely the kernel of the sum of the actions of the
elements fixing $x$. Squaring a polynomial separating the remaining
orbit points makes their first derivatives disappear. Multiplying by a
centered coordinate retains the corresponding component of the sum.
Invariance gives the reverse inclusion.

The [application](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrbitDifferential.lean)
uses one ambient map on the chart. At each free lift there is a local
holomorphic left inverse and every holomorphic germ at the lift extends
through that map. On a subspace containing the lift, equality of the
stabilizer order and the order of the pointwise fixing group gives an
immersion on the subspace and a local left inverse there. The
[registered test](../../../../test/LeanGeometryTests/ShrinkerCircleOrbitDifferential.lean)
uses the source of an ordinary power chart. Only tangential parameters
are recovered on the hyperplane.

The independent client tests an anti-invariant direction for an order
two stabilizer and checks free holomorphic germs and the recovery of
branch parameters and covectors almost everywhere with the same ambient
map. The lead strictly checked a byte-identical copy at
`.research/independent/<sha256>/IndependentSZ102.lean` with exit zero.
Its SHA-256 is `f6bd7220033d06d5f9faee917c761c988b33fd5b698c486f18052756c771dada`.

## Reconciliation and checks

The reviewer upheld the judgment after checking eighteen earlier
reviews and [the checkpoint](../../BranchPause.md). The exceptional set
for the tangential assertion can be fixed before choosing covectors.
The negative test assumes an anti-invariant direction and does not
construct a specific shrinker. No full inverse is asserted at a branch
point or an intersection. Keep the earlier support, compatibility,
chart restriction and isolation hypotheses. The cutoff argument
concerns the three specified pairings only.

SZ102Kernel attempt 1 at `3133e8ea` passed from `handoff-base`, source digest
`dabbb5eaae55e995b7316ab6ebaf793675e4eac3bf724c936663c822b0e05b43`.
All 112 affected modules and 112 registered clients passed, as did
the joint import and all eighteen earlier independent clients. The
audit covered 5,119 declarations in 369 modules including 2,478 private
declarations. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The analytic image, the structure sheaf, the full test space, prime
components and the ordinary Ricci current require further proof.
This includes the question of residual terms on deeper strata. The
textual questions on pp. 6 and 8 remain open. This judgment covers
neither the full (3.4) and (3.16) nor Sun–Zhang 3.1 and 3.10 or the
four Xu–Zhang conclusions.
