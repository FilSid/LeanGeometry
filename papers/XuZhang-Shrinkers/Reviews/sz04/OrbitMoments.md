# Ambient coordinates on the finite quotient

## Source expectation

The reviewer first read [the same two sources](Ratio.md#expectation-from-the-sources)
and checked their digests. For (3.3)–(3.7) keep the perturbed Hamiltonian
and the normalized circle, with $\eta=J\nabla u$, on the same nonempty
regular level. There is no assumption of positivity of the level, freeness
or a Ricci sign. The finite quotient slices are to give ordinary normal
analytic charts of dimension one less than the original complex dimension.
The local embedding used for test forms needs a locally closed analytic
image and the correct structure sheaf. In original dimension $m+2$ the
test bidegree is $(m,m)$ and its real degree is $2m$. Supports may
meet singularities. Order two gives coefficient $+\pi$ in the Ricci
formula. Invariance alone does not give descent of smooth forms at the
origin of the sign quotient of the complex plane of dimension two.

## Initial judgment

The candidate over `d2c5df7b` uses the sums of all coordinate
monomials up to degree twice the group order. Allowing a constant
coordinate permits padding. Products of shifted coordinates separate
finite orbits even with multiplicities. Radial growth and the central
fiber give [properness](../../../../LeanGeometry/Geometry/Complex/OrbitMoments.lean).
Faithfulness is unnecessary. On an
[actual chart](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrbitMoments.lean)
the map $P$ restricts to a topological embedding of the chart image.
Its lift is the orbit polynomial on the full slice, including the branch
locus. Values outside the chart image have no prescribed meaning.

The reviewer accepted this local conclusion and the
[application to weighted pullbacks](../../../../test/LeanGeometryTests/ShrinkerCircleOrbitMoments.lean).
The cusp parametrization $s\mapsto(s^2,s^3)$ shows why a proper
injective holomorphic map by itself would not prove the analogous
analytic assertion. The independent client takes a regular level,
chooses a chart and fixes $P$ before choosing supports or forms. It
checks separation of orbits and the derivative of the polynomial
in the actual pullback. The lead checked a byte-identical copy of
`.research/independent/<sha256>/IndependentSZ101.lean` with exit zero.
Its SHA-256 is `62f3ad9a8001999902c4f9f6d61314ae298da0f07109b69f8e1cf7c537fbe990`.

## Reconciliation and checks

The first build on `a2b7524ac10aac600fe4e9fd351c8640bb0e8bf7`
needed the sum interchange import in ShiftedCoordinateSums. The reviewer
checked the change and approved tree `2bebc3e23e6af568179100a711dbe8a398f5ea08`
at `b43d7738`. SZ101Moments attempt 2 from `handoff-base` passed with
source digest `6b6c84d661a1bedfe5132a4378af747a8dce081e89ace8256cc2dea34b17d6f6`.
All 103 affected modules, 103 registered clients and their joint import
passed. All seventeen earlier independent clients passed again. The
audit covered 5,071 declarations in 360 modules, including 2,447 private
declarations. Only `Quot.sound`, `Classical.choice` and `propext` occurred.

After checking all seventeen prior reviews and [the checkpoint](../../BranchPause.md)
the reviewer upheld the initial judgment. Compatibility on the free
locus is still required when comparing different representatives.
For $w=s^2$ the invariant smooth cutoff factor $|s|^2$ descends to
$|w|$, which need not be smooth at the origin. The earlier cutoff
limits concern three particular pairings. Identifying the sheaf,
ordinary forms, global prime components and Ricci current, including
possible terms on deeper strata, remains open. Keep the chart
restrictions, the case of dimension zero and the textual issues on
pp. 6 and 8 separate. No full claim for (3.4), (3.16), Sun–Zhang
3.1 or 3.10 or the Xu–Zhang conclusions follows.
