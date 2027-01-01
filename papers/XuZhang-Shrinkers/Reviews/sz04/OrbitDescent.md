# Holomorphic germs on an embedded quotient chart

## Source expectation

The independent reviewer first read [the source passages](Ratio.md#expectation-from-the-sources).
For each nonempty regular level of the same normalized Hamiltonian the
slice has complex dimension one less than the original manifold. The
center group is the actual finite stabilizer. For a germ at a different
lift, only the subgroup fixing that lift acts on its local ring. Pullback
should identify analytic functions on the quotient with invariant
analytic functions on preimages, compatibly with open restriction and
changes of chart. The quotient should also be normal. The source does
not specify how to prove these assertions on germs.

For a power on a line every invariant analytic germ at the origin
is a germ in the power coordinate. At a nonzero point there is no
invariance restriction. A smooth quotient point can carry a nonzero
boundary coefficient. The simultaneous sign action in two dimensions
gives an isolated singularity without a divisorial coefficient.

## Initial judgment

On tree `a3427218cc7c6cf6b659efd956a5058414d8b021` over `bd935ee2` the reviewer
accepted the [analytic descent](../../../../LeanGeometry/Geometry/Complex/OrbitAnalyticDescent.lean)
at every lift of a finite linear quotient. The stabilizer need not be
trivial and the representation need not be faithful. The
[kernel](../../../../LeanGeometry/Geometry/Complex/OrbitCauchyKernel.lean)
represents the sum of the Cauchy kernels away from their poles. The
polydisc separates the chosen point from the rest of its orbit.
All coordinates of the nearby translates avoid the corresponding
circles. Only the elements fixing the chosen lift contribute to the
integral. For slice dimension $n$ at a point $z$ the normalization
is $|H_z|(2\pi i)^n$.

On the [actual chart](../../../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrbitAnalytic.lean)
the embedding, open ambient set and equations are chosen before any
lift and any function. The projection maps the neighborhood filter of
a lift onto the neighborhood filter of the orbit. Thus equality of
germs downstairs can be checked at one lift. The
[registered application](../../../../test/LeanGeometryTests/ShrinkerCircleOrbitAnalytic.lean)
treats the local representation of a given scalar function on any open
subset of the chart image. The independent client starts with a germ
upstairs, checks the equivalence with stabilizer invariance and obtains
uniqueness downstairs and analyticity at all lifts of the point.
The lead strictly checked a byte-identical copy at
`.research/independent/<sha256>/IndependentSZ105.lean` with exit zero.
Its SHA-256 is `7f2392ed9a43430dcba4bb3391b29577f80c24b480e361f042e611aa720591e9`.

## Reconciliation and checks

SZ105Descent attempt 1 at `9162268b` passed from `handoff-base`, source
digest `0cbdd0452a08c53aff48b86362f1710ac9a107b8e819384ec464bd6f07f595c6`.
All 140 affected modules, 140 registered clients, their joint import
and the twenty-one earlier independent clients passed. The audit covered
5,234 declarations in 397 modules, including 2,544 private declarations.
Only `Quot.sound`, `Classical.choice` and `propext` occurred.

The reviewer upheld the judgment after checking the twenty-one earlier
reviews and [the checkpoint](../../BranchPause.md). This gives the
missing germ criterion in the local image of SZ103. It supplies the
nonvanishing and integral arguments needed after SZ104. At a branch
point the proof uses the stabilizer order without taking a full inverse.
Uniqueness concerns the function germ on the quotient. Ambient
representatives can differ off its image.

Changes of analytic chart, gluing, the local algebra comparison and
normality require further work. The scalar result does not give
descent for arbitrary smooth forms. Retain the earlier restrictions
on supports, free comparisons, level derivatives, isolated power
charts, chart orders and generic orders. The ordinary currents and
global prime components, including possible terms on deeper strata,
remain open. Treat dimension zero separately. The textual questions
on pp. 6 and 8 remain unresolved. The full conclusions (3.4), (3.16),
Sun–Zhang 3.1 and 3.10 and the Xu–Zhang theorems are outside this review.
