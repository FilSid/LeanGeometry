# Xu–Zhang proof roadmap

## Research goal

Follow the [required proof order](#required-milestones) for Xu–Zhang
1.2, 1.3, 1.4 and 1.5. Obtain Sun–Zhang 3.1 and 3.10 before any
splitting, with no Ricci sign. Keep the full statement and the same
witnesses. Require strict clients, joint audit and independent review.
All four claims remain unfrozen.

## Current task

**Paused after [SZ106](#sz106).** Resume only on instruction.
The research branch `feat/xu-zhang-kahler-shrinkers` now includes the
[returned proofs and checks](SZ106Pause.md#integration-on-the-research-branch)
through `d39c433f`. Bounded holomorphic extension across the zero set
of one nonzero germ is unique on the quotient and compatible with
changes of chart. All four endpoints remain open.
If authorized, start from the [quotient client](../../test/LeanGeometryTests/ShrinkerCircleBoundedExtension.lean).
For a general thin analytic subset recover agreement at the extra
zeros and glue uniquely on open sets. Full normality and (3.4) remain
unproved. See [saved work](SZ106Pause.md#saved-work), [restart](SZ106Pause.md#restart-only-on-instruction)
and the [§4 gaps](BranchPause.md#section-4-in-manuscript-order).

## Local results on overlaps

For Sun–Zhang (3.3)–(3.7) the [smooth and ramification terms](../../test/LeanGeometryTests/ShrinkerCircleRamificationChange.lean)
agree separately on compatible tests at `5f78f98c`.
[SZ89](Reviews/sz04/LiftedTests.md) at `a363b5d9` gives tests on both
lifts of an ambient representative with compact support on the overlap.
[SZ90–91](Reviews/sz04/Partition.md) at `66eaa52f` give a smooth
partition on lifts and independence of both sums for compatible fields.
[SZ92](Reviews/sz04/Representatives.md) at `3201669f` weakens support
to vanishing after pullback and compares local representatives.
[SZ93](Reviews/sz04/BranchIntegral.md) at `4fbc76e5` computes each branch term
on a measurable set of orbit representatives.
[SZ94](Reviews/sz04/BranchPieces.md) at `c0cc73ff` computes absolutely convergent
series on disjoint measurable pieces in ordinary power charts.
[SZ95](Reviews/sz04/BranchPartition.md) at `d3bf4271` proves independence of
ordinary partitions and linear parameters on the locus of generic order.
[SZ96](Reviews/sz04/BranchCoordinate.md) at `53f80525` treats the exceptional
set in a compatible ordinary branch coordinate.
[SZ97](Reviews/sz04/CoordinatePartition.md) at `c2ccdf32` supplies actual power charts
and allows multiple ordinary coordinates along one branch.

SZ81–82 give continuous
densities on orbit charts and the same directional weak pairing on one
lift near each point. See [the caller](../../test/LeanGeometryTests/ShrinkerCircleRamificationOverlap.lean#L46)
and the [entry points](#overlap-tasks). SZ81Overlap passed for five
modules, five clients and 156 audited modules. The [local review](Reviews/sz04/RegularReduction.md) passed at `ebc11516`.
SZ83 glues the correction across the entire overlap at `9589af05`.
The [weak pairing](../../test/LeanGeometryTests/ShrinkerCircleRamificationRatio.lean#L48)
allows supports across changes of local lift. SZ83Ratio passed for six
modules, six clients and 157 audited modules. See the [review](Reviews/sz04/Ratio.md).
SZ84A–D compare compactly supported forms on one cover. SZ84R1–2
handle exceptional sets in each slice and count full chart fibers.
See the [test](../../test/LeanGeometryTests/ShrinkerCircleRamificationTestForm.lean)
and the [degree calculation](../../test/LeanGeometryTests/ShrinkerCircleFiberMultiplicity.lean).
See [SZ84 review](Reviews/sz04/TestForms.md) at `a61d4d5d`.
SZ85–86 give the lifted Ricci formula on arbitrary complementary forms.
The [client](../../test/LeanGeometryTests/ShrinkerCircleRicciTestForm.lean)
uses the full arrangement on one lift. [SZ86Ricci](Reviews/sz04/LiftedRicci.md) passed at
`e5196422` for 19 modules, 19 tests and 171 audited modules.
SZ87 compares the normalized pairings on different covers on a common
open overlap. See the [client](../../test/LeanGeometryTests/ShrinkerCircleChangeOfCover.lean).
SZ87Cover passed for 26 modules, 26 tests and 178 audited modules.
See the [review](Reviews/sz04/ChangeOfCover.md) at `9a5d093c`.

SZ88Slices passed for 30 modules, 30 tests and 182 audited modules.
See [the separate comparisons](Reviews/sz04/SeparateTerms.md) at `5f78f98c`.

SZ89Lifts passed for 35 modules, 35 tests and 187 audited modules.
See the [construction](../../test/LeanGeometryTests/ShrinkerCircleLiftedTests.lean)
and [support restrictions](Reviews/sz04/LiftedTests.md).

SZ91Partition passed for 41 modules, 41 tests and 193 audited modules.
See [the regular level client](../../test/LeanGeometryTests/ShrinkerCirclePartition.lean)
and [review](Reviews/sz04/Partition.md) at `66eaa52f`.

SZ92Representatives passed for 46 modules, 46 tests and 198 audited
modules. See [the caller](../../test/LeanGeometryTests/ShrinkerCircleRepresentatives.lean)
and [review](Reviews/sz04/Representatives.md) at `3201669f`.

SZ93Branch passed for 51 modules, 51 tests and 205 audited modules.
See the [caller](../../test/LeanGeometryTests/ShrinkerCircleBranchIntegral.lean)
and [scope of the coefficient calculation](Reviews/sz04/BranchIntegral.md).

SZ94Pieces passed for 55 modules, 55 tests and 214 audited modules.
See the [caller](../../test/LeanGeometryTests/ShrinkerCircleBranchPieces.lean)
and [ordinary branch pieces](Reviews/sz04/BranchPieces.md).

SZ95Partition passed for 60 modules, 60 tests and 219 audited modules.
See the [caller](../../test/LeanGeometryTests/ShrinkerCircleBranchPartition.lean)
and [coordinate independence](Reviews/sz04/BranchPartition.md).

SZ96Coordinate passed for 65 modules, 65 tests and 224 audited modules.
See the [caller](../../test/LeanGeometryTests/ShrinkerCircleBranchCoordinate.lean)
and [exceptional points](Reviews/sz04/BranchCoordinate.md).

SZ97Coordinates passed for 70 modules, 70 tests and 229 audited modules.
See the [client](../../test/LeanGeometryTests/ShrinkerCircleBranchCoordinatePartition.lean)
and [review](Reviews/sz04/CoordinatePartition.md).

SZ98Weighted passed for 78 modules, 78 tests and 238 audited modules.
See the [client](../../test/LeanGeometryTests/ShrinkerCircleWeightedBranchIntegral.lean)
and [review](Reviews/sz04/WeightedBranchIntegral.md).

SZ99Level passed for 86 modules, 86 tests and 343 audited modules.
See the [unit scale client](../../test/LeanGeometryTests/ShrinkerCircleFiniteRicciFormula.lean)
and [review](Reviews/sz04/FiniteRicciFormula.md).

SZ100Cutoffs passed for 94 modules, 94 tests and 351 audited modules.
See the [application to a regular level](../../test/LeanGeometryTests/ShrinkerCircleOrdinaryCutoffs.lean)
and [review](Reviews/sz04/OrdinaryCutoffs.md).

SZ101Moments passed for 103 modules, 103 tests and 360 audited modules.
See the [lifted tests in orbit coordinates](../../test/LeanGeometryTests/ShrinkerCircleOrbitMoments.lean)
and [review](Reviews/sz04/OrbitMoments.md).

SZ102Kernel passed for 112 modules, 112 tests and 369 audited modules.
See the [ordinary branch client](../../test/LeanGeometryTests/ShrinkerCircleOrbitDifferential.lean)
and [review](Reviews/sz04/OrbitDifferential.md).

SZ103Equations passed for 121 modules, 121 tests and 378 audited modules.
See the [chart equations](../../test/LeanGeometryTests/ShrinkerCircleOrbitEquations.lean)
and [review](Reviews/sz04/OrbitEquations.md).

SZ104Polarization passed for 130 modules, 130 tests and 387 audited modules.
See the [product of the denominators](../../test/LeanGeometryTests/OrbitCauchyDenominator.lean)
and [review](Reviews/sz04/OrbitPolarization.md).

SZ105Descent passed for 140 modules, 140 tests and 397 audited modules.
See the [open set application](../../test/LeanGeometryTests/ShrinkerCircleOrbitAnalytic.lean)
and [review](Reviews/sz04/OrbitDescent.md).

SZ106Extension passed for 149 modules, 149 registered clients, their
joint import, 23 independent clients and 406 audited modules. See the
[review](Reviews/sz04/BoundedExtension.md) and [pause record](SZ106Pause.md).

## Overlap tasks

The following table records the completed work and its original scope.
The drafts were kept separate. No row assigns work during the pause.

| Item | Difficulty and dependencies | Conclusion and use |
| --- | --- | --- |
| SZ81 | Max, SZ59, SZ78–80 | Keep the same transverse transition. Compare the quotient densities and obtain the change of their logarithms off the divisor and almost everywhere. |
| SZ81J | High, SZ59, SZ80 | For a holomorphic local diffeomorphism and an analytic unit, their Jacobian times the unit has pluriharmonic log squared norm even at intersections. Use in SZ81. |
| SZ81Q | XHigh, SZ59, SZ79 | Descend the squared modulus of the full product divided by the real reduced determinant to a continuous function on the actual orbit chart. Prove the formula at every lift. |
| SZ81W | High, SZ78–79 | Pair the logarithm of a holomorphic unit with the local complex Hessian of every compactly supported real twice differentiable test. Prove integrability and zero integral. |
| SZ81E | XHigh, SZ81Q | Extend a continuous factor of a ratio across its zero set through a continuous open map. Use density for uniqueness on all fibers of a neighborhood. |
| SZ81W2 | High, SZ81W | Transfer a weak pairing for locally integrable potentials which differ almost everywhere on the test support by the logarithm of a holomorphic unit. |
| SZ81Q2 | High, SZ81Q, SZ79 | Identify the zero set at every lift and show that lifts with nonzero density are dense throughout the chart. |
| SZ82P | High, SZ79, SZ81Q | On every test support in a chart, prove integrability of the lifted logarithmic density paired with the complex Hessian. Identify its integral with that for the full potential. |
| SZ82 | Max, SZ81 | Compare the resulting potentials on the orbit space and identify the change on every lift. Check complementary forms, degrees and the current at intersections separately. |
| SZ83 | Max, SZ82 | Glue the positive multiplicative correction on the entire overlap, including its zero-density locus. Prove compatibility on triple overlaps. |
| SZ83Q | High, SZ81Q2 | Prove density of the nonvanishing locus on the actual orbit chart, then uniqueness of continuous multipliers on any open subset. |
| SZ83W | High, SZ81W2 | Allow a real correction locally given by logarithms of possibly different analytic units at every point of the support. |
| SZ84F | XHigh, SZ82 | Identify existing intrinsic complementary form tests and the conventions needed to pair with actual weak complex Hessians. |
| SZ84R | High, SZ79 | Determine what remains to exclude residual mass over multiple branches for the full divisor measure and general tests. |
| SZ84A | High, SZ83 | Pass a directional weak identity to the wedge of the scalar Hessian with a constant complex test form by the alternating sum. |
| SZ84B | XHigh, SZ84F | Define the normalized second order operator on complex-valued real alternating test forms. Compute its value on a scalar times a constant form. |
| SZ84C | High, SZ84F | Extend a pairing for decomposable tests to every form-valued test using the finite dimensional real basis. |
| SZ84R1 | High, SZ84R | Prove invariance of the ramification integral under changes on the exceptional set and preserve integrability of each slice. |
| SZ84D | Max, SZ83 and SZ84A–C | Evaluate the weak identity against arbitrary smooth compactly supported complex-valued real forms on the common lift, in particular forms of complementary bidegree. |
| SZ84R2 | High, SZ84R1 | Count points in a fiber within the full invariant chart at generic points of each hyperplane. Compare the fiber degree and the group order and deduce the normalized coefficient. |
| SZ85A | XHigh, SZ84A | Evaluate the wedge of the two normal covectors with a complex form on an adapted frame using associativity and the one-form calculation. |
| SZ85B | High, SZ84D | Compute a top-degree complex-valued form after any complex linear automorphism of the chart. Identify its real determinant with the squared norm of its complex determinant. |
| SZ85C | High, SZ84R1 | Construct the oriented real frame on complex coordinate space recursively, with the two normal vectors first. Compare it with a frame adapted to a hyperplane. |
| SZ85D | XHigh, SZ84A | If the directional integrals of a scalar Hessian represent a fixed real two-form, identify the integral after wedging with a constant complex form. |
| SZ85E | Max, SZ85A–D | Prove Poincaré–Lelong for one hyperplane, with the integral of the restricted complementary form in its actual complex orientation. |
| SZ85F | High, SZ84C | Extend an identity between an ambient integral and a weighted slice on a different space from decomposable tests to arbitrary ones. |
| SZ85G | High, SZ84R1 | Pass from one logarithmic factor to the entire ramification product, using almost everywhere equality and integrability for every summand on both sides. |
| SZ85H | High, SZ85C | Prove that Lebesgue measure for the ordered real basis is the standard product measure of the complex chart. |
| SZ85 | Max, SZ85E–H | Test the full product against all compactly supported forms of complementary degree with actual tangential integrals. |
| SZ86A | XHigh, SZ85D | Transfer a directional identity with variable right hand side to a wedge with a constant complex form. |
| SZ86B | High, SZ84D | Compare a lifted corrected potential with the sum of the smooth and ramification potentials against the Hessian of any form, using support and almost everywhere equality. |
| SZ86C | High, SZ84R1 | Show the entire complex-valued tangential integrals against restrictions are unchanged by arbitrary exceptional modifications. |
| SZ86D | High, SZ84D | Prove naturality of the test complex Hessian under local holomorphic coordinate changes in the two covering spaces. |
| SZ86 | Max, SZ85 and SZ86A–D | Lift both densities by the first projection and test the full height formula against every compactly supported complex-valued real form of complementary degree. |
| SZ87A | XHigh, SZ86D | Compare top degree density pairings on two domains under a holomorphic change of coordinates, for compactly supported compatible test forms. |
| SZ87B | High, SZ84R2 | On the actual circle chart, split the inverse image of a small free open set into disjoint translates indexed by the chart group. |
| SZ87C | High, SZ86 | Glue local equalities of normalized integrals on a common open image by a countable disjoint measurable refinement. |
| SZ87D | High, SZ84R2 | Express the normalized integral of an invariant density over all translates of a free sheet as its integral on that sheet. |
| SZ87 | Max, SZ87A–D | Use the transition and the free locus of full measure to compare normalized pairings on different covers of the overlap for compatible tests. Keep the same potential downstairs. |
| SZ87E | High, SZ87B | Prove that the free part of an overlap is open and Lindelöf. The lifted integral does not change upon restriction to this set. |
| SZ87F | High, SZ87A | Deduce the real Jacobian transformation rule under each chart group element from invariance of a test form on the lifted overlap. |
| SZ87G | High, SZ87F | Prove that pullbacks from a common system of smooth functions on the overlap are compatible and invariant, by the real chain rule. |
| SZ87H | High, SZ87B | Show that an invariant smooth compactly supported test on a lifted overlap can be transported locally along the actual transitions, with unique value on the free locus. |
| SZ88A | XHigh, SZ59 and SZ86 | For lifts of a single point, find a local holomorphic transition on which the reduced Ricci form pulls back, using the reduced determinant law. |
| SZ88B | High, SZ59 and SZ86 | Pull the reduced Ricci form back by each chart group element. |
| SZ88C | High, SZ87A | Compare the top exterior product of a real two-form and a complementary test form under a local biholomorphism. Prove the corresponding integral change on an injective sheet. |
| SZ88D | High, SZ86 | Pair the smooth reduced Ricci form wedged with any test on the lifted overlap, with integrability, and use it in the full formula without the shrinker assumption. |
| SZ88 | Max, SZ87 and SZ88A–D | Compare the normalized smooth terms and deduce equality of the normalized weighted hyperplane integrals on the two lifts. |
| SZ89A | High, SZ84R2 | Prove that the preimage in a full chart of a compact subset of its image is compact. Retain the chart domain. |
| SZ89B | High, SZ87G | Prove smoothness on an open set of the pullback of a smooth form by a smooth map, in real coordinates and arbitrary degree. |
| SZ89C | High, SZ84 | Extend a smooth form on an open set by zero given compact support inside the set, producing a test function with its actual values. |
| SZ89D | XHigh, SZ59 | Show that smoothness of an orbit function on one lift implies smoothness on the other lift of the overlap. |
| SZ89 | Max, SZ88 and SZ89A–D | Pull back a common ambient form, with support compact on the overlap, and compare both terms without assuming the existence of the two lifted tests. |
| SZ90A | High, SZ88D | Define the normalized smooth Ricci functional on chart fields at the complex frame. Prove finite additivity for finite families of compactly supported tests in the chart. |
| SZ90B | High, SZ88D | Define the normalized sum of weighted reflecting hyperplane integrals on chart fields. Prove finite additivity for compactly supported smooth fields. |
| SZ90C | High, SZ89C | Given a smooth field on one chart and a quotient cutoff with compact support in the common image and smooth pullback, multiply and extend it by zero to a test on the overlap. |
| SZ90D | XHigh, SZ89D | For a point in a chart and a neighborhood, construct a smooth nonnegative function supported on a compact subset of the neighborhood, equal to one near the point. Use the actual orbit projection and group. |
| SZ90 | Max, SZ88 and SZ90A–C | On a finite chart cover, compare the sums of the two pairings for two subordinate partitions by multiplying their weights and interchanging the finite sums. |
| SZ90E | High, SZ89D | Extend smoothness of a compactly supported quotient function from one chart to every other chart of the reduction. |
| SZ90F | High, SZ90D | For a finite family of smooth nonnegative orbit functions equal to one somewhere at each point, normalize by their sum. Keep each support in the given compact set. |
| SZ91 | Max, SZ90D–F | Choose finitely many local cutoffs covering a compact level quotient and construct a subordinate smooth partition, then use SZ90. |
| SZ90G | XHigh, SZ90A–C | Compare both normalized pairings of fields multiplied by a single smooth quotient cutoff supported inside the overlap. |
| SZ91A | XHigh, SZ90D | On a compact quotient covered by the given charts, extract a finite family of cutoffs, with at least one equal to one at each point. |
| SZ92A | High, SZ89 | Obtain a compactly supported lift assuming only vanishing of the pulled back tensor outside a compact set of orbits. |
| SZ92B | High, SZ84R2 | Prove that free lifts are dense in each chart and in each lifted overlap. Use this to identify continuous fields agreeing at free lifts. |
| SZ92C | High, SZ87G | Show that an ambient pullback field on a chart is invariant under the chart group and compatible with transitions without any support assumption. |
| SZ92D | XHigh, SZ86A | Compare the complex Hessians of representatives pulled back by a holomorphic map, allowing critical points and only local smoothness. |
| SZ92 | Max, SZ89 and SZ92A–D | Use agreement of smooth pullbacks at free points to remove the need for ambient tensor support and show independence of representatives for the two terms. |
| SZ92E | High, SZ89D and SZ92A | Transport vanishing of the ambient pullback off a compact subset of the common image from one lift to the other via the actual transition. |
| SZ92F | High, SZ90C | On a chart, identify the Hessian of a compactly supported test with the sum of Hessians after applying a finite smooth partition, including cutoff derivatives. |
| SZ93A | XHigh, SZ84R2 | For the abelian chart group and a reflecting hyperplane, restrict the representation to the hyperplane and transport it to its complex tangent coordinates. Keep the same group. |
| SZ93B | High, SZ88C | On a complex hyperplane, compare the oriented restriction of an invariant real-degree test with its translate by a complex linear equivalence. Obtain the real Jacobian factor. |
| SZ93C | XHigh, SZ78 | In fixed tangent coordinates on a reflecting hyperplane give a measurable set meeting almost every orbit once by disjointizing a countable family of actual power charts. |
| SZ93D | High, SZ87D | Compare a normalized integral with its restriction to a measurable selector when almost every orbit has exactly r group elements carrying the point to the selector. |
| SZ93 | Max, SZ93A–D | Push the weighted tangential integral to one sheet per orbit with factor 1−1/r and identify the remaining local integrals in the ordinary power charts. |
| SZ94A | XHigh, SZ93C | Select countably many disjoint measurable tangent pieces, each in a single power chart. The projection is injective on their union and covers precisely the branch seen in all such charts. |
| SZ94B | High, SZ78 | Identify the branch of an ordinary power chart with the open tangent domain by the coordinate map and its inverse. |
| SZ94C | High, SZ93D | Sum an integrable density on a disjoint sequence of measurable pieces, using on each piece a possibly different field that agrees there. Include absolute summability. |
| SZ94D | XHigh, SZ92D | Compare restrictions of ambient pullbacks to a complex linear subspace for maps agreeing as germs on the subspace only. Apply to the normal power and the identity. |
| SZ94 | Max, SZ93 and SZ94A–D | Compute the contribution of each branch as an absolutely convergent sum in the tangent coordinates of ordinary power charts. Identify the test by pullback there. |
| SZ95A | XHigh, SZ94A–B | From an exact partition of the ordinary branch patches by inverse charts obtain a BranchPieces for fixed tangent coordinates. Deduce almost everywhere coverage from the power chart theorem. |
| SZ95B | High, SZ93B | Give the change of variables for a complex linear change of tangent coordinates on a measurable piece, including integrability in both directions. |
| SZ95C | High, SZ94D | Give the absolute real determinant relating top form densities before and after a change of tangent parameters, with only pointwise differentiability. |
| SZ95D | XHigh, SZ94B | Characterize the union of all ordinary power patches by the exact stabilizer on the branch. Record the pointwise order and the exceptional locus in the same chart. |
| SZ95 | Max, SZ94 and SZ95A–D | Prove the same formula for an ordinary chart partition with independent tangent coordinates on every piece, without assuming coverage or null sets on the lift. |
| SZ96A | XHigh, SZ95D | In tangent coordinates on a reflecting hyperplane show that the set where the order is larger than the generic order is null. Prove nullity of its image by any ordinary coordinate differentiable on the exceptional lifts. |
| SZ96B | High, SZ95B | Transport integrability and a set integral under an injective differentiable map on a measurable set, allowing singular derivatives and a target set equal almost everywhere to the image. |
| SZ96C | High, SZ95C | Prove the top form Jacobian identity at the point of a holomorphic change of parameters, without assuming an invertible derivative. |
| SZ96D | XHigh, SZ94 | Restrict the pieces to an open subset of the quotient. Prove measurability and a bijection onto the ordinary generic branch in that subset. |
| SZ96 | Max, SZ96A–D | In any ordinary branch coordinate whose restriction to the lift is holomorphic, integrate the test over the full parameter domain, including points with larger stabilizer. Relate it to the normalized branch integral with the same support. |
| SZ97A | XHigh, SZ94B | From an actual power chart and a tangent parametrization give inverse ordinary branch coordinates and differentiability of the representative on the parameter domain. |
| SZ97B | High, SZ78 | Prove holomorphicity of the ordinary power chart pulled back through the projection at every lift above its source, including translates of the original sheet. |
| SZ97C | High, SZ96B | Restrict an injective change of variables with almost everywhere image to a measurable subset of the target. Keep the integral and integrability conclusions. |
| SZ97D | XHigh, SZ96D | For disjoint ordinary parameter pieces covering all points of generic order, show their preimages cut a measurable partition of the chosen representatives. |
| SZ97 | Max, SZ96 and SZ97A–D | Sum over ordinary coordinates that may meet points of larger order. Remove the restriction of a single coordinate per branch and prove independence. Supply actual charts on the generic locus. |
| SZ98A | XHigh, SZ89 and SZ92 | Encode a weighted ambient pullback by the product map of the weight and the representative. Prove the pointwise identity on the lifted chart. |
| SZ98B | High, SZ97 | On an ordinary branch coordinate show that the density of the product pullback is the weight times the original density. |
| SZ98C | High, SZ90 and SZ92 | Produce the compactly supported test with values equal to the weighted ambient lift and prove its pullback formula on the chart. |
| SZ98D | XHigh, SZ95 | Prove that two distinct reflecting hyperplanes cannot give the same orbit on their generic strata inside a chart. Exclude all points of intersection from these strata. |
| SZ98E | High, SZ87 and SZ88 | On a single chart identify the normalized weak logarithmic integral with the sum of the smooth Ricci and ramification pairings including the positive factor 2π. |
| SZ98F | XHigh, SZ97 | Prove that one choice of ordinary coordinates per branch works simultaneously for all real weights and all ambient representatives differentiable on the lift. |
| SZ98G | High, SZ92 | Deduce equality of the two weighted sums from a single ambient map and form on the quotient and compactly supported partitions on two chart families. Use the actual overlap theorem to discharge compatibility. |
| SZ98 | Max, SZ97 and SZ98A–G | Compute the ramification part of the glued weighted pairing in ordinary coordinates and prove independence of the chart family, partition and admissible branch coordinates. |
| SZ99A | XHigh, SZ68 and SZ91 | Choose a finite family of actual restricted quotient charts with both the level derivative and the Ricci identity everywhere. Produce a subordinate partition on any compact regular level. |
| SZ99B | High, SZ68 and SZ86 | For a chart with the reduced Ricci identity, integrate the exact smooth expression with the true derivative and the quotient correction. Include integrability and equality to the normalized smooth pairing. |
| SZ99C | High, SZ98 | Choose the ordinary coordinates on a finite chart family before any tests in a fixed target. Construct weighted tests and the ordinary/logarithmic decomposition for arbitrary local representatives. |
| SZ99D | XHigh, SZ56 and SZ68 | Match the actual derivatives of the reduced forms under a common transition of two restricted charts. Identify them with the curvature of the orbit line on the same neighborhood. |
| SZ99E | High, SZ68 and SZ70 | For an exponent killing the stabilizers relate the metric curvature of the powered orbit line to the actual derivative with its exact factor. Keep the exponent fixed across all charts. |
| SZ99F | XHigh, SZ92 | Establish compatibility on the free locus for ambient tests in distinct spaces by local factorization through smooth changes of ambient coordinates. Only require agreement of the forms on the tangent images. |
| SZ99G | High, SZ92 and SZ98 | Compare the ordinary branch and logarithmic sums for two finite systems of local representatives with different target spaces. Assume agreement only on free orbits and keep arbitrary admissible branch coordinates. |
| SZ99 | Max, SZ98 and SZ99A–G | Give the weighted weak identity at every compact regular level of the normalized soliton circle in positive transverse dimension. Use the actual derivative, quotient correction and ordinary branch integrals. Test at unit scale. |
| SZ100A | XHigh, SZ90–91 | Given a compact subset of an open set of the orbit space covered by quotient charts, construct one cutoff in [0,1] agreeing with one there, supported on a compact subset of the open set and smooth on every lift. |
| SZ100B | High, SZ91 | Exhaust an open subset of the quotient of a finite covering family by an increasing sequence of compact subsets. Use only local Euclidean countability. |
| SZ100C | High, SZ89 | Multiply any smooth compactly supported test on a chart by the lift of a cutoff smooth there. Retain its original support bound and keep the new support above the compact cutoff support. |
| SZ100D | XHigh, SZ87 | For uniformly bounded real weights tending to one at each free orbit prove convergence of the normalized smooth Ricci pairing. Use the integrable density of the original test. |
| SZ100E | High, SZ88 | Prove convergence of the normalized ramification pairing for weights tending to one almost everywhere in the tangential coordinates of every reflecting hyperplane. |
| SZ100F | XHigh, SZ95 | For almost every parameter in any tangential equivalence, show that each orbit above the chart domain lies in the source of an actual ordinary power chart on its branch. |
| SZ100G | High, SZ87 and SZ95 | On the orbit space define the union of free chart images and all ordinary power chart sources. Prove openness and the exact membership tests for use on any chart. |
| SZ100 | Max, SZ98 and SZ100A–G | Choose one sequence of quotient cutoffs supported on that union before all tests. Establish convergence of both terms and of the weak logarithmic pairing on each chart and finite families without a derivative bound on the cutoffs. |
| SZ101A | XHigh, finite products | Show that equality of all coordinate product sums, with a constant coordinate allowed, implies equality of sums of products of shifted coordinates. Keep the same finite index set. |
| SZ101B | High, finite interpolation | Given one vector and a finite family of vectors, choose a product of shifted coordinates which is nonzero at the given vector and zero at all the other vectors. Allow repetitions and dimension zero. |
| SZ101C | High, finite sums | Separate two finite families by a function nonzero at a point of the first family and zero at every different point and on the second family. Retain the full multiplicity. |
| SZ101D | XHigh, finite products | For coordinate moments of a linear action bound each centered coordinate after dilation by a real factor at least one from below by that factor times its initial norm. |
| SZ101E | High, compact sphere | Prove properness of a continuous map with a singleton central fiber and radial norm growth at least linear beyond the unit sphere. Cover a trivial domain as well. |
| SZ101F | XHigh, SZ89 | Factor a continuous proper orbit separator through the actual projection on a chart. Prove the resulting map on the chart image is a topological embedding. |
| SZ101G | High, finite group actions | Prove complex smoothness and invariance of coordinate product sums of a finite continuous linear representation. |
| SZ101 | Max, SZ101A–G and SZ99 | Construct finite dimensional ambient maps on the quotient charts with holomorphic lifts separating orbits. Prove the topological embedding statement and test a pullback. The analytic image and the sheaf of tests still require proof. |
| SZ102A | XHigh, SZ101A | Express the orbit sum of a shifted coordinate product as a continuous linear functional on the finite moment target. |
| SZ102B | High, SZ101B | At a vector x choose a shifted product nonzero there and zero on every distinct orbit point. Encode its square times the centered j-th coordinate in the same two copies of the group. |
| SZ102C | High, SZ101G | Compute the derivative of a squared smooth factor times a centered coordinate along a linear map. Include the case where the factor vanishes. |
| SZ102D | XHigh, SZ101B | Differentiate the group sum of the squared separator times a centered coordinate. Only terms fixing the base point survive. |
| SZ102E | High, SZ101G | For any invariant differentiable map, its derivative annihilates vectors whose sum over the stabilizer is zero. |
| SZ102F | XHigh, SZ95 | On a generic reflecting branch, show that the actual stabilizer of a lift fixes every tangent direction of that hyperplane. Also treat free orbits. |
| SZ102G | High, inverse function theorem | At a point where a holomorphic map has injective derivative, construct a holomorphic local left inverse on the ambient target. |
| SZ102 | Max, SZ101 and SZ102A–G | Determine the exact kernel of the derivative of the moment map at every lift. Obtain a local inverse over free orbits and injectivity on tangential directions at points of generic order. |
| SZ103A | XHigh, Newton identities | Over a complex commutative algebra show that a subalgebra containing the first N power sums of N entries contains their elementary symmetric functions. |
| SZ103B | High, Vieta | If a complex subalgebra contains the evaluated elementary symmetric functions, prove each entry integral over it. |
| SZ103C | High, Nullstellensatz | Given an integral polynomial substitution show that every common complex zero of its kernel is the image of a point. Prove the converse too. |
| SZ103D | XHigh, noetherianity | Replace the common zeros of a polynomial ideal in finitely many variables by the simultaneous vanishing of finitely many polynomials. Show they give holomorphic functions. |
| SZ103E | High, SZ101 | Represent each transformed linear coordinate by a multivariate polynomial and identify the orbit sums after evaluation. |
| SZ103F | XHigh, SZ101 | Realize every coordinate power sum through the group order as a single padded coordinate of the formal moment map in any complex algebra. |
| SZ103G | High, SZ101 | For a closed map and an open saturated set realize its image as the intersection of an ambient open set with the full image. Apply on the actual circle chart. |
| SZ103 | Max, SZ101 and SZ103A–G | Cut out the orbit image in the finite moment space by finitely many holomorphic polynomial equations on an open set. Keep the established chart map and test the local statement. |
| SZ104A | XHigh, finite products | For an endomap of a finite index set compute the signed sum over all subsets containing its range. It is one for surjections and zero otherwise. |
| SZ104B | High, finite products | Expand the d-th power of a sum over a subset of d indices as a sum over endomaps with image in that subset, retaining repeated coordinates. |
| SZ104C | High, finite maps | Show the sum over surjective endomaps of coordinate products equals a positive integer multiple of the product of all entries. |
| SZ104D | XHigh, SZ103A | Extend membership of the first N power sums of N entries in a complex subalgebra to membership of every power sum using Newton identities. |
| SZ104E | High, finite products | Given bounded mixed sums over a family, show that every subset sum of coordinates has power sums in the subalgebra through degree N. |
| SZ104F | XHigh, SZ101 | Realize a product of at most N shifted coordinates, summed over the group, by a polynomial function of the shift and the orbit coordinates. |
| SZ104G | High, holomorphic operations | Form the complex subalgebra of scalar functions that factor through a given map by a holomorphic function on its entire target. |
| SZ104 | Max, SZ103 and SZ104A–G | Prove the polarization identity and unrestricted mixed moment descent. Apply it to all powers of the polydisc Cauchy denominator jointly with the contour variables. |
| SZ105A | XHigh, SZ103A | Identify the next-to-last elementary symmetric function of a nonempty finite family of nonzero complex numbers with the product times the sum of reciprocals. |
| SZ105B | XHigh, Cauchy formula | If each pole coordinate misses its circle and at least one lies outside, prove that the corresponding polydisc Cauchy integral vanishes. |
| SZ105C | High, parameter integrals | Prove analyticity in a finite dimensional parameter of the torus integral of a jointly holomorphic kernel, using only analyticity along the torus at that parameter. |
| SZ105D | High, finite action | Inside any given neighborhood of a lift choose a closed polydisc so small that nearby orbit points avoid all boundary circles and lie inside precisely for elements of the original stabilizer. |
| SZ105E | High, torus integral | Commute the torus integral with a finite sum of continuous integrands and allow replacement of their sum by a function agreeing just on the distinguished boundary. |
| SZ105F | XHigh, SZ101 | On an actual chart relate an ambient representative of a lifted scalar germ to one downstairs. Check analyticity of the pullback and invariance at the stabilizer. |
| SZ105G | High, SZ104 | If the product and the next-to-last symmetric sum admit entire lifts, show that the sum of reciprocals has an analytic lift at every point where the product does not vanish. |
| SZ105 | Max, SZ104, SZ103A and SZ105A–G | Recover invariant holomorphic germs from the ambient coordinates using the finite sum of Cauchy kernels and a torus around one orbit point. Check higher stabilizers as well as the free locus. |
| SZ106A | XHigh, identity theorem | At a point where a scalar analytic germ is nonzero as a germ, find a complex line on which it has an isolated zero or no zero at the center. |
| SZ106B | High, compactness | Along the chosen line, find one positive radius with closed discs in a prescribed neighborhood and no zeros on their circles after all small translations. |
| SZ106C | XHigh, removable singularities | In one variable prove the Cauchy formula at zero for a function bounded and analytic off the zeros of an analytic function, nonvanishing at zero and on the circle. |
| SZ106D | High, TauCeti | Prove the translated circle average of the function analytic in its center when the function is analytic along the circle. |
| SZ106E | High, identity theorem | Two analytic germs agreeing where a nonzero analytic germ does not vanish agree as germs. Include products and division at nonzero values. |
| SZ106F | XHigh, SZ105 | Use a holomorphic transition to compare scalar analyticity of lifts at arbitrary representatives in two different charts. No freeness assumption. |
| SZ106G | High, SZ105 | If an invariant scalar function on a slice admits an analytic extension off an invariant exceptional set, average the extension over the stabilizer without losing germ agreement. |
| SZ106 | Max, SZ105 and SZ106A–G | Prove unique local extension of bounded holomorphic functions off the zeros of a nonzero scalar germ on the actual quotient. Obtain chart independence. Distinguish the extension criterion from a formal assertion about local rings. |

## Regular quotient

At the original regular orbit, the two real form evaluations in
`../scratch/xz03/Join.lean` reduce the invariance question to equality
of the imaginary parts of the Hermitian pairings. Version 3 passed
strict checking (Join.strict.log). XZ03Volume attempt 1 at ddae1567 covers SZ57,59,60,61 and SZ62Power
(6 modules and registered tests, 60 declarations). SZ58 attempt 1 at 5240a84e
covers the linear Poincaré–Lelong formula (14 declarations). Both audits
found only the three standard axioms. SZ49,55 independently reviewed at
b169b3d3, reports under `../scratch/R-XZ03-49-55/`. For the generic branch fix the same pointwise stabilizer,
coordinates and domain as [SZ55](#sz55). The transverse dimension may
be zero in the smooth calculation. Separate the power chart calculation
from the extension past intersections and nonreflection loci.
Use drafts `../scratch/xz03/SZ<id>*.lean`, strict library and registered
caller checks plus transitive axiom audits. Only integrate checked work.
No pending statement below is a premise supplied by the shrinker.

| ID | Difficulty and dependency | Target and decisive client |
| --- | --- | --- |
| SZ56 | XHigh, SZ26,53 | On a compact regular level one exponent kills all stabilizers. Prove representative independence, cocycle and agreement with the holomorphic multipliers on overlaps. |
| SZ57 | High, SZ52 | For compactly supported C² tests inside an open set and a potential C² there, justify both integrals and transfer both derivatives. Use the actual smooth reduced log determinant. |
| SZ58 | XHigh, SZ52 | Use a complex linear automorphism, its real Jacobian and transformed vectors. Compare defining equations for the same hyperplane. |
| SZ59 | High, SZ47,50 | Convert form pullback to determinant pullback including the squared norm factor, then remove that factor for the finite action on the slice. |
| SZ60 | Max, SZ55 | Count the r sheets in the change of variables for Lebesgue measure under a positive integral normal power, without any missing branch mass. |
| SZ61 | High, SZ32,40 | For each fixed hyperplane, exclude further stabilizers and intersections by measure zero in that hyperplane. Check in the actual representation. |
| SZ62 | Max, SZ49,55,59,60 | Carry the invariant smooth density to the ordinary orbit image. Compare the off-branch transformed density and its continuous log remainder at coefficient 1−1/r. |
| SZ63 | Max, SZ60,62Power | Conjugate by the same linear equivalence in both variables. Apply the weighted map equality also on the actual invariant domain. |
| SZ64 | High, SZ62Power | The adjugate of the differential sends each test direction to its normal part plus the Jacobian times its tangential part. Verify the pulled-back complex Hessian on the whole chart. |
| SZ65 | XHigh, SZ57 | For holomorphic complex vector fields with zero divergence prove the tested Hessian identity with varying directions. Include the normal power adjugate fields of SZ64. |
| SZ66 | XHigh, SZ58,62Power | Identify the normal coordinate with a first coordinate and prove the weak formula in the original ambient coordinates. |
| SZ67 | High, SZ64 | Prove the integral of every compactly supported directional derivative along each adjugate field and its imaginary multiple is zero. |
| SZ68 | Max, SZ62–67 | Test the continuous remainder on the quotient by pulling back compactly supported tests. Apply the variation and the logarithmic term with a single stabilizer order. |
| SZ69 | High, SZ62,63 | Compare the measure of the actual reduced determinant and the exponential of the coarse log volume via the restricted power map. Prove local integrability. |
| SZ70 | XHigh, SZ56 | Form the complex line bundle and its metric over the ordinary level quotient from the uniform power and the transition cocycle. |
| SZ71 | XHigh, SZ57,66 | Sum the Poincaré–Lelong formula over distinct reflecting hyperplanes at weights r−1. Compare with the smooth lifted Ricci identity on the entire uniformizer. |
| SZ72 | High, SZ40,55 | For an abelian group prove each normal linear coordinate has invariant squared norm. Identify the kernel, normalized coordinate and descent on all of the slice. |
| SZ73 | Max, SZ41,44 | Use equivariance of the transition and its invertible derivative to biject hyperplanes through two lifts of the same point, preserving their entire fixing subgroups in the circle. |
| SZ74 | Max, SZ55 | Prove local holomorphic descent through a normal power with trivial action on tangential parameters. Work at the ramification locus. |
| SZ75 | High, SZ43,48,50 | Remove the neighborhood-of-center restriction on the actual level derivative, or show the precise sufficient shrinking and arbitrary orbit client. |
| SZ76 | Max, SZ55,62,74 | On the overlap of genuine power charts prove the ordinary change is holomorphic, including along the branch, using the local lift and the power descent theorem. |
| SZ77 | XHigh, SZ72,73 | At any lift factor the pullback of a normal linear coordinate by the chosen hyperplane equation times a holomorphic unit. Use equality of germs and derivative invertibility. |
| SZ78 | Max, SZ62,68,71,72 | On P.U identify the pulled-back coarse log density with the full ramification expression up to smooth pluriharmonic terms and a null set. Check every simple branch. |
| SZ79 | High, SZ71,72 | Form the product of all normal coordinates to orders r−1. Show its log squared norm is the ramification potential almost everywhere, its zero set the union and its squared modulus invariant in the abelian case. |
| SZ80 | XHigh, SZ73,77,79 | Compare the products under a holomorphic transition by one analytic unit including intersections. |

XZ03Products at c940fc5a covers SZ78–80 (63 declarations, three clients).
The [overlap client](../../test/LeanGeometryTests/RamificationProductTransition.lean#L69)
uses the chosen transition at every incident hyperplane. The product
comparison holds as germs even through their intersections. See the
[exact remaining descent](BranchPause.md#first-open-use-on-resumption).
XZ03Units at a8ced4f3 covers SZ76–77 (31 declarations, two clients).
Use the chart transition at ShrinkerCirclePowerTransition test line 71,
and the simultaneous units at ReflectionUnit test line 80.
XZ03Overlap at ee5af91d covers SZ73–74 (24 declarations, three clients).
XZ03BranchRicci at b459c2a7 covers SZ68 (13 declarations, one client).
The [unit-scale test](../../test/LeanGeometryTests/ShrinkerCircleBranchRicci.lean#L83)
chooses one soliton circle before the chart, branch, test and directions.
The [theorem](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchRicci.lean#L134)
keeps arbitrary scale, the actual measure, the level derivative and the
correction pulled back from the quotient. The pairing is directional
on a power chart. The global current remains open.
See the [earlier reviews](Review.md#resumption-from-b169b3d3) and the [local reviews](Review.md#local-reviews-from-handoff-base).

XZ03Ramification at 5cd68cba covers SZ71,72,75 (59 declarations,
four clients). The pairing on the entire uniformizer includes
intersections. SZ75 shrinks the slice preserving the same level family.
XZ03Bundle at 7b44c578 covers SZ70 (48 declarations, registered caller).
The XZ03Transfer batch at 8b4dfc99 covers SZ69 and the general transfer
lemma of SZ68 (23 declarations, two clients). Use NormalPowerWeakHessian
test line 48. Apply on the very same chart as SZ62 and SZ66.

Checks at this stage use the local check_batch records under `.lake/checks/`.
SZ56 attempt 1 (e29e7988) covers powered transitions and their metric
(40 declarations). XZ03Branch attempt 1 (5aa33091) covers SZ62–64 and
SZ66 (65). XZ03Directions attempt 1 (958e2ebb) covers SZ65 and SZ67 (15).
Each named audit covers its local modules. The [final joint
check](BranchPause.md#verification-at-a95afa1f) includes the final registry. XZ03Cone attempt 1 at 958e2ebb and
`../scratch/xz03/check15.py` checked Theorem 1.5 in isolation, all
192 imports (2323 declarations), five registered tests and the independent
client. These are compiler results. R-Theorem15 recorded an automatically
supplied historical hint before the source comparison.

## The original singular argument

R-Theorem15 initial at 958e2ebb found a valid alternate argument for
the conclusions under the conventions in LocalPause. The new source-order
requirement also applies to §4. Keep that argument and build the following
route separately. Independent auxiliary estimates may be proved ahead of
their geometric instantiation. The final callers must consume the earlier
proofs in the displayed order. All references are to manuscript.tex.

| ID | Difficulty and dependency | Target and decisive client |
| --- | --- | --- |
| C41 | Max, locally bounded weights, 821–914 | Construct the resolution, exceptional divisor logarithm and convex cutoffs of Lemma 4.1, with uniform convergence on compacta and energy on every compact set. |
| C41L | XHigh, C41 | Prove the Levi lower bound on the log divisor cutoff from holomorphic section and smooth Hermitian weight. Keep the constants independent of j. |
| C42 | Max, C41, 917–1005 | Local Caccioppoli estimate, Fatou, smooth approximation and finite energy integration by parts for all the printed Lipschitz tests. |
| C43 | Max, C42, 1008–1081 | Use the same global eigenframe and its volume character, Cartan and weighted divergence to obtain both drift equations after shifting f. |
| C43M | Max, C43 frame | From the anticanonical eigenframe of weight r and power m, prove the pullback by time t of its reciprocal density is scaled by exp(−2rt/m), also as a measure. |
| C43D | Max, C43 frame | Use the infinitesimal identity for that eigenframe to compute divergence of ∇f with respect to its volume, then weighted drift with the same character and Cartan shift. |
| C45M | XHigh, C42–43, 1100–1134 | From smooth scalar tests of the potential drift and pairing, test by a decreasing cutoff and by f times that cutoff. Derive ∫ f = n μ(X) and ∫ f² ≤ n(n+1) μ(X) without assuming either moment. |
| C45K | Max, C43, C45M | Integrate the pulled back weighted volume identity in time, justify Fubini from the first moment and prove κ = 2n. |
| C45F | High, C42, C45M,K | Test with (R−f)₊, then pass to the global bound ∫ ‖∇f‖² ≤ 2n μ(X). |
| C45P | XHigh, C42, C45F | Test the harmonic difference with θ_R exp(−aφ), take R→∞ and then a↓0. Deduce zero difference energy and constancy. |
| C45J | Max, C41–45P | Recover smooth rigidity, cone metric and currents from these very steps in both public callers. Recheck the non-pluripolar product convention. |

XZ03ConeTests at be07afe4 covers the cutoff construction of C41, C45M
and C45F (40 declarations, three clients). The cutoff requires the proper
map, regular lift and exceptional squared norm. A blowup of the singular
ideal gives an effective Cartier divisor but need not be smooth. No general
resolution has been located. The measure estimates use the printed test
identities. XZ03CutoffFamily at 11af20f8 makes the same moment
cutoffs available to C45P. XZ03LocalMass at f3a99c3e covers C42 through
local energy and C45K conditional on the volume character (16 declarations).
XZ03Energy at a95afa1f covers C45P through zero integrated difference
energy (six declarations). See [the remaining premises](BranchPause.md#section-4-in-manuscript-order).
C43M was inspected only. C41L, C43D and C45J have no new proofs.

## Verified interfaces

### SZ106

At `d39c433f`, [bounded extension on the slice](../../LeanGeometry/Geometry/Complex/BoundedAnalyticExtension.lean#L20)
allows zeros at the center. The [transition](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleAnalyticTransition.lean#L42)
compares any two lifts of one point. On an actual quotient chart
[the single-chart statement](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBoundedExtension.lean#L33)
returns uniqueness downstairs. The [all-chart statement](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBoundedExtension.lean#L68)
allows a varying witness on the complement. Use the [registered client](../../test/LeanGeometryTests/ShrinkerCircleBoundedExtension.lean)
and [independent test](Reviews/sz04/BoundedExtension.md#initial-judgment)
for their joint use. See [the first unresolved question](SZ106Pause.md#first-unresolved-question).

### SZ55

The [Jacobian client](../../test/LeanGeometryTests/NormalPowerMap.lean#L47)
uses the transverse normal power at the actual stabilizer order. Its
[reassessment](Reviews/sz03/49-55/Reconciliation.md) covers SZ49 and
SZ55 at b169b3d3.

## Pause details

See the [current pause](SZ106Pause.md). The following records predate the local work.

**Last result.** SZ0–26 and 31 give the sign-free scalar, covering,
flow, torus, convexity and regular-circle steps. SZ6 was an external
reuse investigation. SZ27–30 and 32–55 give the local regular
reduction, including the variation and smooth Ricci formula,
generic branch power model, weak Hessian of a coordinate logarithm
and local orbit-line data. See the
[precise domains](ReductionPause.md#the-available-equations).
The [fresh judgment](Reviews/sz03/49-55/Reconciliation.md)
now covers SZ49 and SZ55. SZ53 has a supplementary local check.

**First open problem.** Derive (3.4) as an equality of currents on
the actual quotient in Sun–Zhang pp. 6–7. Establish the descended
log volume and divisor multiplicities, account for intersections and
higher codimension strata, and prove compatibility of the test
pairings. The model calculation yields the factor 2π. Its use for
the actual divisor still needs proof. Record the printed codimension
issue separately. See the [gap](ReductionPause.md#the-gap-between-the-two-local-calculations).

SZ56–58 were scoped only. Their
[entry points](ReductionPause.md#preserved-work-and-unproved-steps)
are tensor-power descent, local integration by parts and non-coordinate
hyperplanes. No proof is running. The global log pair, positivity
(3.16), the polarized Fano fibration in 3.1 and the noncompact case
of 3.10 remain open before the original splitting argument.

**Required proof order after the author's corrections at c061b5bf.**
Read the [new source requirements](Reviews/SourceOrderExpectationLocal.md).
Work toward the actual associated
polarized Fano fibration in Xu–Zhang lines 259–303, 539–550 and the
simple connectivity used in lines 778–784. The alternative proof
that supplies a trivialized holomorphic family after obtaining parallel
fields does not satisfy this request. Do not use a preliminary splitting
or whole-space rigidity to construct the fibration or prove the topology
in this route. The author authorized a branch push only.

## Required milestones

1. **Sun–Zhang, pp. 5–12.** For a complete Kähler–Ricci shrinker at
   any positive scale, establish scalar nonnegativity, properness,
   the gradient and Killing flows, and finiteness of the universal
   covering without a Ricci sign. Check the compact case separately.
   These statements now have independent local reviews in the
   [review index](Review.md). Compact Fano algebraicity is still pending.
2. **Structure.** Starting with the normalized Hamiltonian circle, prove the
   reductions and their log pairs. Establish the high-level
   stabilization, generation, equivariant embedding and Stein
   factorization. The requested output of Sun–Zhang 3.1 is an actual
   polarized Fano fibration and quasi-projectivity. Prove 3.10
   independently of the smooth splitting. Search external Lean
   sources and verify the exact hypotheses and licenses before reuse.
3. **Xu–Zhang.** Work on the regular part of that same fibration,
   without assuming a globally smooth affine base or a holomorphic
   trivialization. Supply the direct image for varying complex fibers.
   Use the original descent, measure equality, saturation, Bochner
   identities, complete horizontal leaves, density and global de Rham
   argument. Recheck the dependencies of 1.2 and both corollaries.
4. **Corollary 1.4.** Keep the original wording “is rigid”. Its
   Kähler conclusion is directly the global holomorphic isometry
   with a compact Fano Kähler–Einstein manifold times the complex
   Gaussian, with no quotient group in this statement or deduction.
   Keep the complex dimensions, the backward pullback identity,
   and the integral on that same factor. The [direct conclusion](../../LeanGeometry/Bridges/Kahler/ShrinkerFanoProduct.lean)
   at 6ed87c0c [passes given 1.2](Reviews/SourceOrderCurrentLocal.md).
   Replace its dependency on the earlier proof of 1.2 when the required
   proof is available. The general Riemannian quotient comparison is
   separate from the paper target.
5. **Theorem 1.5.** Keep the previously checked proof and supply the
   [original §4 argument](#the-original-singular-argument). Recheck shared changes. Before a
   new freeze, obtain current independent judgments and author
   confirmation. Changes to the registered upstream entries mean
   the branch checker requests main-library evidence at the final
   head. Run it again for the actual destination and revision.

## Earlier analytic route through 96f3c171

The following passes and qualifications describe the earlier
development only. Reuse individual proved inputs where applicable.

1. **Separation of the family proof.**
   At 5c641d4f the direct image still received the auxiliary parallel
   frame. This has been resolved in the application. The replacement
   for the external fibration input (74daad79) supplies a holomorphic
   family. The normalization of a single differential (3c6f4092) and
   change of labels (68cae210) fix π = A ∘ Z. The direct image for a
   given family (07784947) and radial limit from the regular-base
   argument (88c760a3) are combined at 8242fb5a. The complete family
   theorem (0e0f436e) uses the same π for the measures, horizontal
   geometry and actual product. The [proof dependency test](../../test/independent/XuZhangJointSmoothEdges.lean)
   checks that no preliminary frame, whole-space projection or
   supplier is used in this family theorem, and that both corollaries
   reach it via Theorem 1.2.

   The nonradial steps already checked are the first Bochner Hessian,
   backward endpoints (87cee996), holomorphic convergence (985995b1),
   kernel and base dynamics (8217e5f1), entire sections (8103ae4b),
   maximal leaves with constant induced metric (53b6dec7), smooth
   descent (f3d2c3ff), variable Levi geometry (c151b56f, 77c56a3e),
   transfer of the metric from the leaf (b04e2d70, 905c4719), and the
   flat base with rigidity of the rates (dc3a61fe). Corollary 1.4 now
   gives the complex trace in dimension n−k at bf6a2c68 and the
   equivalence of Riemannian rigidity with the compact Fano
   Kähler–Einstein product at fe2afa56. The topological supplement
   applies to connected coverings.
2. **Analytic fibration input.** The whole-space argument supplies a
   smooth limit, without assuming an algebraic fibration. Use its
   parallel frame and proper growth (91cf9730) for holomorphic
   coordinates Z with 2G = a‖Z‖². The gradient rate is c8cbbf20.
   Proper holomorphic submersions to a complex vector space have
   connected fibers by local convexity and properness (e091dad3).
   All values are regular and the flow descends uniquely (249d5acf).
   The resulting map, the full regular locus and its common flow
   were first obtained at e1b10d44. The new input theorem retains
   a marked holomorphic trivialization and a positive reference
   form on the zero fiber. It gives no product metric, parallel fields,
   density or radial formula to the application. The construction already
   uses the parallelism from the auxiliary projection estimate.
   This method uses a stronger auxiliary projection estimate than
   Sun–Zhang. It does not prove their general structure theorem.
3. **Xu–Zhang §3.** For a given homogeneous projection, the local
   differential bound (839c2328), simultaneous fiber atlas and
   concavity (0926b5a6) give a smooth parallel limit at 5a63bc5c.
   The measure and transport results at 939d828c give μₛ = ν = μ
   with the weak Levi form of G/a on the regular base. The normalized
   mixed volume disintegration (f6bc46c6) identifies its coefficient
   with 2^d V_F first almost everywhere (8b32ddab) and then on
   every regular fiber (71cf3d17). Proposition 3.5 at cf361795 uses
   the same projection and volume at every time. The component
   quotient case also gives transport at negative times (93def7f2).
   The local L¹, monotonicity and saturation steps give the projection
   in the proof of 7abae659. At 7cc5657c each compact connected
   regular fiber fills an entire slice, giving compactness. The
   rank-one argument now gives all directions on holomorphically
   locally trivial families over an arbitrary complex base (22830f05).
   The general case of varying complex structure and the higher-rank
   direct image theorem are separate from this application.
   In the earlier version a1916425 the shrinker supplied one π, a holomorphic
   trivialization by the preliminary parallel gradients, the tensor
   frame and its L² integral, all-direction curvature, JW invariance
   and orbit concavity. The Jacobian and chart changes (39279103,
   89f1b02c, 76653ca1) give concavity of the normalized projected
   measures on all regular balls. The actual direct image proof was
   passed explicitly to the three consumers in d6c2f1de. Their
   general forms (8177fe16) retain the direct fiber estimate by default.
   The [radial formula](../../LeanGeometry/Bridges/Kahler/ShrinkerRadialMeasure.lean)
   at d512777d and the [horizontal isometry](../../LeanGeometry/Bridges/Kahler/ShrinkerRegularGeometry.lean)
   at 641296ad use this same π. A constant shift has no effect on G.
   The actual induced volume of each fiber is the same Euclidean
   density at every point by 25a8ad07. This uses the weak Levi identity
   for the radial potential from ea7d6fd3, including d = 0. For the
   analytic descent of functions and flow without a prescribed action,
   see abb1c6a0. The two Bochner arguments in 1735e409 identify the
   real Hessian of G/a and the parallel lifts of the Euclidean frame.
   They give the parallel projection and horizontal curvature using
   1d9aa2cd. Integrating the very same coordinate gradients at f19ab557
   identifies every labeled slice and only requires one compact fiber.
   The oriented frame is available globally here, so the proof does
   not need a density extension from a smaller regular locus.
   The auxiliary construction still trivializes the family and uses
   a splitting on the cover before the measure argument. The product
   metric of X is obtained after that argument in the joint proof.
4. **Theorems and review.** Simple connectivity is now proved at
   33ce26f6. The auxiliary splitting and the positive-point
   corollary are at 893afbd7, with no topological assumption beyond
   the connected Hausdorff manifold setting. The regular-base
   splitting with centered Gaussian potential and Corollary 1.3
   are at 09f83768. Corollary 1.4 uses the complete gradient flow
   before any Ricci sign (c18a07be), then this splitting, compact
   integration (13b82c6d) and the real Einstein and trivial quotient
   witnesses with the same Gaussian potential (71cb85a8). See the
   [review index](Review.md#local-independent-reviews-after-the-cloud-handoff).
   1.5 passes at e7c2ab90 with the recorded conventions. Supporting
   smooth and growth reviews are at ee1dff2f and 7e96309e. Corollary
   1.3 and the two projection results pass at 1705842a. The five
   conditional §3 results pass at 939d828c. The metric fiber coefficient
   and transport pass at 87263895. The three smooth mathematical
   endpoints pass at 4d501d04. The joint route above supersedes that
   revision for the comparison of the proof.
5. **Possible extension of the fibration input.** Independently of the
   whole-space saturation argument, the proper C¹ limit from 7e96309e
   offers a test for rational perturbations at {G = 1}. Propagating
   cG ≤ dG(−Jη) ≤ CG by homogeneity would control the zeros of nearby
   generators. Constructing the compact torus, proper Hamiltonians,
   orbifold reduction, the algebraic basepoint-free input and enough
   global holomorphic functions would still require proofs. A proper
   psh exhaustion alone is insufficient. Do not import a stronger
   algebraic or index theorem as an unverified hypothesis.

## Compact covering obstruction

The universal covering (5180d8a9), lifted completeness and equation
(ae4f8e92, b7d55b6d) and proper lifted potential give finite deck
fibers. On this cover, parallelism (37159159), horizontal flatness
(730e7254), global frame (d7f4e63a), coordinates (91cf9730), and
ordered translations (521eb183) give a compact connected central
fiber with the restricted potential at 218591de. A nontrivial
fundamental group induces a free cyclic action on it (766727b8).

On that compact shrinker the weighted Dolbeault operator plus its
adjoint on exterior sections has a degree estimate and even coercivity
modulo constants (2bdd06eb). Local Friedrichs approximation and weak
duality give dense range (2b297327), and local Rellich estimates give
compactness in the graph norm (c72fbcb5). The smooth cyclic character
multipliers (1300520b) and the graph argument (9c850ebb) now rule out
the free action. No index or fixed-point theorem is assumed. At 039f3108 the
compact argument works with the weighted Ricci equation alone. It
derives invariance of the potential under holomorphic isometries and
no longer needs a holomorphic gradient.

## Whole-space projection and compactness

This auxiliary proof gives 1.3 without a topological hypothesis.
It also provides independently checked estimates for studying the
fibration input. It does not prove the regular-base measure statement.

Choose F = f+b ≥ 1 with |∇f|² ≤ 2aF, ε = exp(−2as), Fₛ = ε F∘Φₛ,
ωₛ = ε Φₛ*ω and G = lim Fₛ. The comparison at time T+log(R/r)/a
along unit speed minimizing segments now proves G/F → 1 at infinity.
For Uₛ = 2ε ∫₀ˢ F∘Φₜ dt we have ddC Uₛ = ωₛ−εω. The finite mixed
integral formula (6f3e4a4a) uses the coefficient u+vε in the comparison
volume. The rank argument (a22d857d) selects the maximal almost
everywhere rank, with strictly positive leading coefficient. Together
with the scalar Laplace inequality (38aa90d4) it yields projection
and constant trace almost everywhere (c96eb83e) **assuming** that
v Var(G) ≤ E(G) under exp(−vG) for every v > 0.

The smooth tilt exp(−v(2εF+aUₛ)) and score Fₛ for 2vε ≤ 1 give
the required inequality (13265f51, d6c2f1e9). Orthogonality to
holomorphic functions in the noncompact estimate (0c7ec35e) follows
from rotation invariance, contraction of the backward flow and a
maximum principle on a compact sublevel (1797e169). Weak trace
regularity (895f2869) then yields the smooth projection. At a single
point of strict Ricci positivity, continuity excludes positive
limiting rank. Properness makes the entire space compact (1705842a).

Resume local drafts from the sibling scratch directory. The integrator
owns registration, commits, dependency builds and joint checks. The
local xzcheck and xzbuild wrappers share five compile slots. The
experiment ledger is outside the library. Each new topic needs a
strict client and an axiom check. Review remains revision specific.

## Cloud checkpoint

The remainder is the historical state at f054d378. Open tasks below
refer to that checkpoint. Use [Current task](#current-task) to resume.

The [dependency table](#dependency-graph-and-outstanding-milestones)
lists the four open connections for 1.2. The [prerequisite assessment](Prerequisites.md)
records the separate costs of Sun–Zhang, Berndtsson and Li–Zhang.
The [smooth review](Review.md#independent-smooth-source-review-through-b29101b1)
covers eight supporting results through b29101b1. The separate
[prerequisite review](PrerequisiteReview.md) at 5502a4b8 covers eight
specific results through 5fb0aaf5. Later work remains unfrozen.

* A5 (integrator). HomogeneousFlow at 9215b8a0 and
  HomogeneousGradient at 670daa10 derive diagonal equivariance,
  holomorphic germs and invariance of all regular strata directly
  from complex infinitesimal weights. FiberSlice at a4143ada and
  LevelManifold at 87235fd9 construct a manifold from local equations
  without assuming a global target manifold. FiberBlocks at 5ed57ff8
  needs descent only over regular values. RegularFiber at afe6eb5e and
  RegularDescent at 9a594030 construct the analytic immersion and the
  descended potential. HomogeneousMetricLimit at 0c19eb14 combines
  these with the original gradient flow and one common limit tensor.
  No analytic direct-image or singular chain hypothesis remains there.
  Next construct the analytic projection, full measure of the regular
  locus, and global topology for D. Properness of the potential is A4.
* B1–2. FiberVariance at 6bcad67e proves the complex L² dual bound,
  FiberVarianceDerivative at 7ef45bf3 and FiberVarianceEnergy at
  b29101b1 show that zero antiholomorphic energy forces constancy.
  FiberVarianceField at 9ee090ee and FiberVarianceOperator at
  c2de70c2 provide smooth tangent sections and the operator product
  rule. FiberVarianceStokes at c8a847c3 gives the complex divergence
  theorem for arbitrary positive volume. FiberVarianceIBP at f8424351
  gives mixed integration by parts. At bdc438be the abstract estimate
  and its kernel criterion also apply to complex observables.
  The coordinate formula at 66679168, the positive trace and
  acceleration field at 232607c0 and the variance criterion at
  7973dea8 leave kernel regularity and the integrated Bochner
  estimate open. See `../scratch/variance-handoff.md`. FiberVariation at
  45995790 and FiberLogConcavity at ddefa8f3 give mass variation and
  log concavity from the variance bound. ScalarOrbit at 5eb0a15d gives
  S′ = R on the actual flow. MatrixEvolution at 0558fb7f,
  MatrixFlowVolume at 815751d3 and TransportedVolume at aa8978d0
  give the determinant derivative and a normalized ambient volume
  cocycle. ScalarTransport at 23241c84 and TransportRestriction at
  72728931 give the actual scalar transport and restriction identity.
  ScalarConcavity at 35df73ec reduces log concavity along compact
  families of trajectories to the Ricci variance inequality. Next
  identify the regular fiber integral with the ambient pushforward.
  Use the negative logarithm of the entire
  fiber density, including the initial density, for the Levi identity.
* B3. PrimitiveBall at 6a898373 supplies the whole preimage, local
  section and the regular projection on a ball. PrimitiveLower at
  82ab42a4 proves positive definiteness on every section from the
  differential estimate on homogeneous coordinates. IntegralBound
  at 0d69bbde, PotentialCutoff at 55f56e9d and WeightedCompact at
  a8f7ae3b provide a one-sided limit lemma, sublevel cutoffs and local
  finiteness. WeightedFlux at 18b2720e and ExteriorDrift at a4333309
  give the one-sided divergence principle. WeightedDivergence at
  a0ea9c51 gives cancellation for integrable flux. DriftMoment at
  ee5cbf3a and DriftEnergy at 5119cdac give mass, first moment and
  Dirichlet energy criteria without a prior energy assumption.
  The next check is the joint specialization to u with
  ⟨∇F,∇u⟩ = λu, L_f u = −λu, L_f F = c − dF and d > 0. See the
  [intended bounds](Pause.md#homogeneous-growth).
  The [energy comparison](Prerequisites.md#lizhang) is preferred
  over the initial exterior adjoint test.
* F15–17 (primitive). The normalized transgression, distributional
  constancy and local estimates are now combined. PrimitiveMassLimit
  at a125ecc1 supplies the positive common factor and vanishing of
  residual trace mass from weak base tests and dominance.
  PrimitiveRadon at 18f2ce4f and PrimitiveMeasurable at 23964f30
  remove the measurable density assumptions. PrimitiveVolumeLimit at
  0c1696a4 supplies the actual pushed Riemannian density, lower bound
  and local L¹ convergence for the normalized positive forms.
  PrimitiveConcavity at 2e1b585f accepts a log-concave representative.
  PrimitiveSaturation at e126ab82 identifies equality in an adapted
  frame from saturation. PrimitiveSection at 286d5fa2 uses one
  section for all charts. PrimitiveOpenForm and PrimitiveAtlas at
  cb8af619 restrict the form and assemble determinant equality from
  an open cover of full measure. PrimitiveRigidity at d9560286 gives
  the saturation conclusion. PrimitiveLocal at 261604b4 uses the
  nonnegative time family at max(s,0) on a full regular ball.
  PrimitiveCriterion at 0d807be5 formulates section positivity and
  log concavity for the actual pushforward. PrimitiveRegular at
  8ca01d30 and PrimitiveProjection at 48e83209 assemble regular
  balls. PrimitiveZero at 32cd227d handles d = 0. PrimitiveFibers
  at 61f82b47 combines these with descent and flow uniqueness.
  For d > 0 both geometric estimates and the full-measure regular
  set are still needed. The common splitting and induced slice
  charts at 4c1095a8 supply the first inputs to the pending change
  of variables. See `../scratch/primitive-handoff.md`.
* A3–4 (cone). FiberMetricLimit at 81ce3026 combines the flow,
  descended potential, regular product charts and weak blocks. It
  assumes the proper projection, analytic descent law and compact
  holomorphic chains. The later A5 result removes the last two
  hypotheses. The first step toward existence is properness of f.
  Lake rejected `+DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs`
  as unknown. Its sources and PotentialGrowth are outside the pinned
  library roots. Keep pins and configuration unchanged. Hessian.Basic
  built. ShrinkerRealKoszul at 5e74efdb computes the real chart Hessian.
  ShrinkerRealChristoffel at a35e5e0f identifies the lowered chart
  symbols. ShrinkerRealHessian at 1ef4dd6c proves the equality for
  any potential with holomorphic gradient. The real interval estimate
  at cdce0ce9 bounds length from the index inequality, endpoint
  values and the scalar gradient bound. ShrinkerRealConnection
  at 50b34198 proves the metric, rotation and trace identities.
  The extended client at d3fe0a3c checks all eleven public types.
  The real Ricci contraction and direct geometric index inequality
  remain open. See `../scratch/real-bridge.md`.
* C4–7 (integrator). The pinned elliptic regularity build and
  separate DG scalar Bochner build were interrupted for this pause.
  The affected callers later built the latter and the required
  DG comparison modules. The TauCeti import remains unavailable.
  The scripts that would import new modules have been stopped.
  SmoothDistribution at 658e2a33 uses the actual SingularSupport
  module. Four consumer probes passed only with upstream signatures
  supplied as binders. Recheck with the real imports in the order
  [listed in the handoff](Pause.md#weak-limit-and-splitting).
* C3–6. HorizontalProjectionTrace at 9de98d24 gives projection and
  complex trace d on the actual flow. LeviTrace, LeviSymbol and
  LeviCoefficients at ed3fe0d8 give a globally smooth local operator
  with positive symbol. LeviDistribution and LeviSum at 05239097
  compute its distributional right side. The cofactor proof of
  smoothness of the inverse metric passed at 05dbb0af after the
  operator norm proof timed out. PrimitiveRestriction at bc9094ed
  identifies the weak matrix of a smooth potential, SmoothProjection
  at 816a63cd extends the identities to the entire chart.
  ProjectionGradient at d00f6fcb and ProjectedLimit at db6da690 prove
  ∇G = P∇f and |∇G|² = 2aG everywhere from the weak formula and
  almost everywhere identification. VolumeEquality at f7850426 uses
  one almost everywhere determinant hypothesis for the projection and
  for compactness in 1.3 with a proper surjection and a base chart.
* C1–2. SchurSaturation at d5daa836 and SchurHorizontal at 0328386d
  produce lifts preserving length. HorizontalRicci at 9f3ddc47 and
  HorizontalNull at 9054464a give nonzero Ricci-null vectors from
  volume equality at a positive base dimension. For 1.3
  [DenseCompact](../../test/LeanGeometryTests/ShrinkerDenseCompact.lean)
  at d13c7a09 proves compactness without D, assuming that equality on
  a dense set and one nonempty compact fiber in a base chart. These
  hypotheses remain to be proved. For 1.4 the scalar argument is
  checked but the splitting is open.
* S16. The positive-dimensional [client](../../test/LeanGeometryTests/ShrinkerSingularShrinker.lean)
  at 458e5d39 and the [point case](../../test/LeanGeometryTests/ShrinkerPointRigidity.lean)
  at 0c0ee485 passed the [fresh mathematical review](Review.md#theorem-15-independent-second-review)
  through 470aff93, including the projection and drift cutoffs.
  The [independent target](ConeExpectation.md) and verdict fix the
  scope. The change at 916aba39 reuses the general transition bound
  and the gradient chain rule. The direct client ShrinkerTransition
  passed, as did the affected shrinker clients in the joint run.
  Refresh the independent review for the new revision. Root
  compatibility, author confirmation and final delivery checks are
  outstanding.

## Earlier milestones

These notes record earlier reductions and checks. The current task
and handoff above supersede any earlier directions to proceed.

**S14–15.** The mixed test method in the
[review proposal](Review.md#proposed-shortcut-for-the-current-and-mixed-powers)
now has the following checks on this branch.

* [MixedProjectionNull](../../test/LeanGeometryTests/ShrinkerMixedProjectionNull.lean)
  at d5e84d17 cancels cutoff derivatives and proves that the discarded
  set contributes zero almost everywhere even for a degenerate tuple.
  It uses local inverses after completing the projection by one coordinate.
* [ProjectionMass](../../test/LeanGeometryTests/ShrinkerProjectionMass.lean)
  at 5c8c1fd3 uses Stokes against one on qⱼ ρ(u) ζ t. The signed
  densities have zero integral. All negative values are confined to
  a compact regular set. CutoffMass at 3aa51e20 gives integrability
  of the limit by Fatou.
* [AffineProjectionShell](../../test/LeanGeometryTests/ShrinkerAffineProjectionShell.lean)
  at f99241cd supplies the shell and the polynomial relation from
  the normal affine presentation. The perturbations have a common
  positive size. [ShellMass](../../test/LeanGeometryTests/ShrinkerShellMass.lean)
  at 1f72d088 removes them using the parallelogram law and multilinearity.

* [TestMass](../../test/LeanGeometryTests/ShrinkerTestMass.lean)
  at 7a419a6f bounds signed ambient Hessians by applying the positive
  estimate twice. [AffineRemoval](../../test/LeanGeometryTests/ShrinkerAffineRemoval.lean)
  at d8b97d91 gives the integral equality with no extra local mass
  assumption. Independent review covers this step and F7–10.
* [AffineRepresentative](../../test/LeanGeometryTests/ShrinkerAffineRepresentative.lean)
  at 80004b56 extends the equality to arbitrary complex matrix tuples
  and derives the compact regular test law by localizing a smooth
  representative. AmbientMixedChart at 70d79c94 proves independence of
  the regular chart. See the review below.

**S15 to S16.** AffineClosed at 4ca43b3e, CurrentTest at 2b6dbe03
and TestLocality at 7349d5be give compact support, additive scalar
tests and the finite partition argument. CurrentPotential at cc27bcfe
specifies the given current and its local potentials on all coefficients.
[CurrentPositive](../../test/LeanGeometryTests/ShrinkerCurrentPositive.lean)
at 3dbfeb72 proves positivity on decomposable tests from the Hessian
identity. [RadialCone](../../test/LeanGeometryTests/ShrinkerRadialCone.lean)
at a6984174 specifies the normalized metric and flows. GradientMoments
at 400cfd61 and AmbientMoments at 7bb566ab address every real power
including zero and the n! normalization. PointCone at c9a0a8ce addresses
the empty family of two-form components in dimension zero.

**S13 and S16 integrated.** The first Weyl build lost a concurrent read
of Lp.Exponent. Its retry and Harmonic.Analytic succeeded. WeakPotential
at 8e653b31 and RegularPotential at fff876ac use the actual imports for
a smooth representative. CurrentAgreement at dbdcdea0 identifies the
global current. NormalizedTorus at e3a49bb9 proves the joint volume
and radial assertions. SingularShrinker at c832c311 uses the given
current and its bounded weak local potentials. ChartLift at 248e704e
identifies the required lift with the immersion condition. The updated
client constructs the lift and converts all ambient gradient moments
against the unnormalized top wedge. The presentation and product
conventions are detailed in [the source index](README.md).

**S10 measure.** TruncatedVolume at 4af4f323 and AmbientProduct at
cac3431d recover the pushforward regular volume by strict truncations
for every positive reference metric. The convention is extension by
zero of the non-pluripolar measure. See [current targets](CurrentTargets.md)
and the [criterion](Criterion.md) for the distinct recursive product
and outstanding source convention.

**Previous S11–12.** The [affine rigidity test](../../test/LeanGeometryTests/ShrinkerAffineRigidity.lean)
at 7bbc32d8 now constructs positive coordinates, equations of the singular
set, the short finite projection and the canonical weight bound using
the same affine presentation. It proves the regular cone metric and
both pushforward volume identities including compact finiteness and
nullity of the singular complement. This does not yet identify the
given current there. The action on functions includes the complexified
dilations exp(−itξ). The compact torus alone acts by rotations.

[TorusFlow](../../test/LeanGeometryTests/ShrinkerTorusFlow.lean)
at eaf13139 now supplies both complex actions and all three regular
flow hypotheses from the infinitesimal rotation in affine coordinates.
SmoothAction proves invariance of the smooth locus by localization.
The charts have local ambient holomorphic lifts. Evaluation covers
all complex points. [CartierTensor](../../test/LeanGeometryTests/ShrinkerCartierTensor.lean)
and [CartierFamily](../../test/LeanGeometryTests/ShrinkerCartierFamily.lean)
convert an equivariant invertible module on the affine variety and
its tensor restriction into generating eigenframes on the same flow.

**Integration at 785e2ed5.** [TorusRigidity](../../test/LeanGeometryTests/ShrinkerTorusRigidity.lean)
uses Laurent coactions on functions and sections. Equivariance of the
anticanonical tensor on the smooth locus remains part of the geometric
input. It gives the real dilation pairing and rotation invariance,
a nowhere vanishing section and the regular cone geometry with
pushforward volumes. The strong public test passed. Independent review covers
the composite at 785e2ed5 and strict truncations at 4af4f323.
A new review must cover the weak and singular extensions.

**S7 checked.** On a compact neighborhood avoiding the other singular
points over u(o), apply the maximum principle with the penalty
|L−L(x)|² for L = (u,hᵢ) where hᵢ(x) ≠ 0. Its differential has a
nonzero kernel vector. Apply the estimate to φ and 2ψ−φ, both with
complex Hessian equal to the given positive form. This yields both
bounds from the local potential without a Hartogs assumption.
The regular vertex needs no projection.

**Method checked in W6.** On the affine model take ℓ = log ∑|hᵢ|² from
homogeneous equations of the singular set. LogSumSquares gives a
pluriharmonic lower support at each regular point. LogWeights gives
a global bound on |dℓ(∇f)| even with unequal real weights. Integrating
the gradient of ℓ times both smooth transitions gives uniform total
energy and vanishing energy on every inner f-sublevel. The cutoff
support is compact by properness on the ambient space. This bypasses
resolution for the particular tests here. ConeEquations groups equal
monomial weights before separating distinct real exponents.

**Background F1–13.** [Shrinker's limit](../../test/LeanGeometryTests/ShrinkerLimit.lean)
at 761f2dfa gives one shift b and one holomorphic gradient flow Φ with
F_t = exp(−2at)(f ∘ Φ_t + b) decreasing locally uniformly to a locally
Lipschitz G. G scales by exp(2at). The scalar estimate at aa45a234 gives
2 exp(−2as) ∫₀ˢ exp(2at) F_t dt → G/a locally uniformly by splitting
at a fixed large time. PrimitiveLimit at d99f7f7e gives the exact formula
ω_s = exp(−2as)ω + ddC U_s. PrimitivePairing at 04868dee identifies
the limit in directional weak Levi tests. PrimitiveVelocity at 01e4fd5f
identifies the limiting pairing on the gradient. PrimitiveGradient at
51924597 gives C¹ regularity of G and the derivative estimate.
[PrimitiveTensor](../../test/LeanGeometryTests/ShrinkerPrimitiveTensor.lean)
at 8545ea77 gives the C¹ potential, positive semidefinite limit
matrix, weak Hessian, coordinate change and homogeneity on one flow.
[PrimitiveSlice](../../test/LeanGeometryTests/ShrinkerPrimitiveSlice.lean)
at fc8a899a passes to the limit after restriction to any holomorphic
slice. PrimitiveCompactImage at e31b3b16 and PrimitiveDescent at
b20b379b give constancy on compact connected holomorphic images
and descent through a quotient. PrimitiveRestriction at 5f411041
compares two pulled-back matrices almost everywhere on the common
domain when the limiting potentials agree. PrimitiveBlocks at 4b5be51d
proves the horizontal block formula by comparison with one section.
PrimitiveSmooth at 5c849157, PrimitiveSchur at f5a9aba7, PrimitiveMass
at f1b09c47 and PrimitivePencil at 67458198 supply joint smoothness,
compact estimates, compact fiber integrals and differentiation of
finite multilinear expansions. Next derive the tested transgression
and determinant estimate for the actual forms. This
requires actual fibers in the final client. No uniform convergence of
metric coefficients has been established.
The pinned
DifferentialGeometry modules Flow.Complete and LinearGrowthComplete
are not exposed as build roots. Flow.CompactSupport built successfully
and its smooth-dependence theorem gives F4 without a support assumption.
The pinned Cheeger–Gromoll theorem needs a minimizing line. Two ends
do not supply it even for ℂ. Munteanu–Wang needs nonnegative sectional
curvature and everywhere positive Ricci. Neither eliminates A–D.

| Step | Owner | Next verified use | State |
| --- | --- | --- | --- |
| H1–H2 | volume, cone | VolumeVariation and GradientCartan give the trace and rotation identities | Checked, review through 05bf38c5 |
| H3–H4 | integrator | HamiltonLocal and Hamilton give the global constant and specialize to constant scalar | Reviewed through 35bef7a0 |
| R1 | integrator | Prove Ric(∇f,·) = 0 and infinitesimal invariance from the affine energy | Checked at ec382916 |
| R2 | volume | Differentiate gP = Ric | RicciEndomorphism at f98170a6 |
| R3 | cone | Constant first trace → constant higher traces → P² = aP and semidefinite Ricci | RicciTracePowers and RicciMoments tested on the algebraic inputs |
| R4 | integrator | Compose R1–R3 with only the original scalar and soliton assumptions | RicciSign reviewed at 498a1ba0 |
| S1 | cone | Remove the backward bounds from 1.5 using positive weights and a locally bounded potential at the vertex | ConeContraction at ba0adc0f |
| W1 | volume | Recover the uncut integral identity by Cauchy estimates and vanishing cutoff energy | ConeCutoff and local energy at f351ae9d |
| W2 | cone | Cauchy inequality for gradient pairings and the product chain rule | Reviewed at 901d4e16 |
| W3 | volume | Derive integrable uncut tests for sublevel-bounded u | ConeTestBounds at c6f47775 |
| W4 | integrator | Equip the same noncompact regular locus with smooth metric and gradient section, then apply compactly supported divergence | GradientDivergence and WeightedStokes reviewed at 72dd693d |
| W5 | integrator | Use the actual cutoff products in W4 to discharge both integral identities in W1 and W3 | ConeIntegration reviewed at ccaa5775 |
| W6 | volume, integrator | Obtain geometric cutoffs from a logarithmic potential | HomogeneousCutoff at b2cec1c6 and AmbientRigidity at e9ef9d69, reviewed |
| F1 | cone | Derive rescaled monotonicity on a shared interval from the actual shrinker | GradientMonotonicity at 8a26b713, reviewed |
| S2 | integrator | Differentiate the eigenform and construct the invariant potential | CanonicalPotential reviewed at 7217e2d8 |
| S3 | cone | Choose one frame from a weight decomposition and take the dual | CanonicalCoefficients reviewed at 7217e2d8 |
| S4 | volume | Transfer the actual weighted measure to the flat volume | ConeVolume reviewed at 7217e2d8 |
| S5 | integrator | Joint regular metric, measure and ambient radius | PolarizedCone at 3c04a405, reviewed |
| S6 | cone | Produce homogeneous defining equations from invariant polynomial zeros | ConeAffineEquations reviewed through dc90fbfe, ConeAffineFamily at d501ae64 |
| S7 | integrator | Bound the equivariant weight by the local potential | VertexWeight reviewed at dc90fbfe |
| S8 | volume | Construct u from the normal affine coordinate ring via codimension and Noether normalization | Reviewed at 3064852a |
| S9 | cone | Recover finite positive homogeneous generators from the algebraic torus | Reviewed at 5c9950a5 |
| S10 | integrator | Prove the global current and normalized measure identities including the singular set | AmbientProduct at cac3431d, AffineRemoval at d8b97d91 |
| S11 | integrator | Obtain complex flow, regularity and velocity from the Reeb action | TorusFlow at eaf13139, TorusRigidity at 785e2ed5 |
| S12 | cone | Construct the family of eigenframes from Cartier data | CartierFamily at 4d9f2ed7 and CartierTensor at 2cd3fe1f |
| S13 | cone, integrator | Bounded weak potential to a smooth regular representative | RegularPotential at fff876ac |
| S14 | integrator, volume, cone | Establish local mass and pass mixed tests through the singular set | AffineRemoval reviewed through d8b97d91 |
| S15 | volume, integrator | Recover the original current on all ambient test components | CurrentAgreement at dbdcdea0 |
| S16 | integrator | Use the original weak potentials, moments, current and polarization in one client | Positive dimension at 458e5d39, point at 0c0ee485, reviewed at 470aff93 |
| F2 | cone | Unique maximal trajectory and continuation by finite endpoint limits | GradientComplete at 928e6205 |
| F3 | volume | Metric speed, Cauchy criterion and limits | GradientEndpoint at a357bcb0 |
| F4 | integrator, cone | Smooth dependence and holomorphic slices of the complete flow | GradientFlow reviewed at 598f8344 |
| F5 | integrator | Pull back using the actual differential on all real times | GlobalMonotonicity reviewed at e994600c |
| F6 | integrator | Local Lipschitz estimates and convergence of normalized potentials | ShrinkerLimit at 761f2dfa |
| F7 | primitive, integrator | Time-integrated primitives and their Hessian | PrimitiveLimit at d99f7f7e |
| F8–9 | primitive | Identify the weak limit and prove C¹ regularity | PrimitivePairing at 04868dee and PrimitiveGradient at 51924597 |
| F10 | primitive | Construct the limit tensor and its transformation laws | PrimitiveTensor at 8545ea77 |
| F11 | primitive | Restrict to holomorphic slices before passing to the weak limit | PrimitiveDescent at b20b379b |
| F12 | primitive | Compare a local product chart with its restriction to a section | PrimitiveBlocks at 4b5be51d |
| F13 | primitive | Use Stokes to evaluate mixed transgression and control the Schur error | PrimitiveTransgression at f14fb3ef, PrimitiveEstimate at 8902ea33 and PrimitiveVertical at 6d967bef |

Local probes and checked scratch sources live in `/workspace/scratch`.
The resumption probe is `ResumeProbe.lean` there. It exposed the missing
Hamilton, global flow, fibration and splitting calls. Repeat with
`lake env lean -DautoImplicit=false -DwarningAsError=true` after building
the modules imported in the probe. Search the pins for equivalent
interfaces before relying on a name miss. Keep the pins fixed.

## Dependency graph and outstanding milestones

The [source record](Expectations.md) controls all input quantifiers,
single witnesses, dimensions, scale and endpoints. The integrator owns
each final client, tests and branch. The independent source reviewer owns
comparison to the manuscript. These milestones stay open until the
corresponding statements work from the stated inputs alone.

| Path | Required connection and present obstruction | Next consumer |
| --- | --- | --- |
| F | Construct a global holomorphic gradient flow with joint C² regularity. F1 gives the normalized speed bound for nonnegative Ricci. F2–F5 give global smooth dependence, holomorphicity and the actual differential. F6–12 give the weak limit. PrimitiveFibers now gives determinant equality from regular projection data and the two estimates in B. | Rescaling in 1.2. RicciSign bypasses this step in the sign argument of 1.4 |
| A | From the smooth shrinker prove the required analytic consequences of Sun–Zhang, global topology and descended dynamics. The regular fiber and horizontal data are currently inputs. | B, C, D |
| B | The transgression and mass limit arguments are checked. Prove the pushforward formula, weighted variance bound and sharp homogeneous differential estimate. | FiberDensityCurvature, FiberDensityMass, FiberDensityConvergence |
| C | From A and B construct the limit form with regularity, prove the product identity for eigenvalues and extend the projection. | HorizontalSpectrum, HorizontalSubmersion |
| D | Prove the geometric Bochner identities and parallelism, completeness and flatness of leaves, and a global holomorphic isometric product with the regular fiber. The current projection arguments work in fixed tangent spaces. | CompactFactor, ProductSlice, ProductShrinker |
| Theorem 1.2 | A → B → C → D, then obtain one actual Gaussian product and the compact shrinking factor with nonnegative Ricci from the given metric. | 1.3 and 1.4 |
| Corollary 1.3 | PrimitiveFibers uses positivity at one arbitrary point. It still needs the regular projection, connected regular fibers, the full-measure statement and, when d > 0, both estimates in B. | Compactness in the original topology |
| Corollary 1.4 | H + R → Ricci sign → 1.2 → ProductEinstein and RealProduct. Check the scalar convention and rigidity with trivial finite quotient. | Rigidity from constant scalar alone |
| S | Define the polarized klt variety and the singular shrinking current of Definition 2.7. Construct the invariant potential, contracting action and weighted measure on the regular locus. | W |
| W | Derive the weighted integration identity for the actual functions and measure, including cutoff limits at the singular set. Identify the vertex and establish the global singular volume equation. | ConeRigidity, ConeMetric and ConeMeasure |
| Theorem 1.5 | S → W → vanishing Ricci and cone geometry of the original current with its given polarization. Include nonisolated singularities. | Singular cone client |

## Real metric and properness

For the real bridge use the real Euclidean model and its existing
smooth metric. Identify the Christoffel correction with the chart
Koszul expression and get the actual hessFun on the same metric.
Then identify the real Ricci tensor and obtain Ric + Hess f = a g.
Check `Comparison.BonnetMyers.LengthBound.sum_index_form_weighted_frame_eq_integral`
and nonnegativity of the index form for a minimizing segment of length
L. For a Hamilton-shifted nonnegative potential F on a unit-speed
segment, F″ = a − Ric(γ′,γ′) and |F′|² ≤ 2aF. On bounded sublevel
endpoints, √F grows at most linearly in distance from the closer
endpoint. Test with w(t) = t(L−t) and integrate w² F″ twice. Control
the positive part of (w²)″ near the endpoints by this upper bound.
The scalar length bound at cdce0ce9 requires strict positivity.
Shift F by a positive constant when applying it. Its geometric
hypotheses still need the weighted frame and integration steps.

## Delivery gate

See [verification at the local pause](SZ106Pause.md#verification-at-the-pause).

**Historical cloud evidence.** The [cloud verification](Pause.md#verification)
preceded the [local checks](LocalPause.md#verification). At d3fe0a3c the strict build of 349 changed
library modules and 348 registered clients passed. The transitive
audit covered 3407 declarations including 2163 private, with only
`propext`, `Classical.choice` and `Quot.sound`. Including the downstream
imports, the combined strict build covered 395 library modules and
553 clients. The extended audit checked 4321 declarations, 2428
private, with the same three axioms. All three independent Kähler
clients and the 12 affected topic entries passed. The full root
build, whole-library acceptance, revision-specific independent
review and author confirmation are still outstanding.

The later local pause remains in effect. Upon authorization to resume,
use the same branch and small checked commits. Reopen affected clients
and reviews. Preserve all four original claims. Only after they pass the
repository acceptance checks, and when publication is authorized,
check the contribution against current main and open one PR. Require
upstream CI. Do not merge.
