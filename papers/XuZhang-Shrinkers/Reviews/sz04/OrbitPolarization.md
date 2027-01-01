# From bounded orbit sums to all Cauchy denominator powers

## Source expectation

The reviewer first read [the sources](Ratio.md#expectation-from-the-sources).
For (3.3)–(3.7) the circle and normalized Hamiltonian must remain fixed.
The regular level is nonempty and its stabilizers are finite. Neither
a sign on the level nor a Ricci sign may be assumed. The ordinary
analytic structure should identify germs on the finite quotient with
invariant holomorphic germs on a slice and be compatible with
restriction and changes of chart. A power on a line, the sign action
in dimension two and the trivial stabilizer distinguish smooth
branches, isolated singularities and free coordinates. Test forms on
the ordinary quotient still require their own descent and support
arguments. The source does not prescribe the following algebraic route.

## Initial judgment

The reviewer accepted the auxiliary results on
`f691e2b14724993e256b9d3f45f85c61c8007e1d` over `0db85ece`.
[Polarization](../../../../LeanGeometry/Geometry/Complex/MixedPowerSums.lean)
uses all ordered products through the group order, allowing repetitions.
Newton's identities give higher powers of each partial sum. Inclusion
and exclusion recover the product with coefficient the number of
surjective endomaps of a finite set. This number is positive and
independent of the entries. It can be canceled over the complex
numbers. The calculation includes empty products and zeroth powers.

For any finite family of indices $a_i$ the
[sum of shifted products](../../../../LeanGeometry/Geometry/Complex/OrbitCauchyDenominator.lean)
admits an entire representative in the moment coordinates and the shift
together. The same ambient map works for every degree. Taking $k$ copies
of the coordinate index set gives the power sums of the Cauchy
denominators. Elements of the stabilizer retain their multiplicity.
The [registered test](../../../../test/LeanGeometryTests/OrbitCauchyDenominator.lean)
uses the product of all denominators.

The independent client treats an invariant coordinate power and
the elementary symmetric function of order one less than the group
order. The latter is the numerator needed for the sum of reciprocals.
The reviewer made the target of one rewrite explicit in the first
test. The lead checked a byte-identical copy of the corrected client
`.research/independent/<sha256>/IndependentSZ104.lean` with exit zero.
Its SHA-256 is `12daa8b7f38977bda5b99022fab2e5eaea6ff8d058d617a76180f46ffdbe09f2`.

## Reconciliation and checks

The first split build on `1b9a1c5258e36cc6d98aadfcfcb80e9da82d3cb3`
required the finite sum interchange import in SubsetPowerSums and the
SubsetPowerExpansion test. The reviewer checked this two-line change.
SZ104Polarization attempt 2 at `c811877e` passed from `handoff-base`,
source digest `afb17362692593544668372e315f21729e5c103e0865a4879ea179b95b060557`.
All 130 affected modules and 130 registered clients passed, together
with their joint import. The audit covered 5,189 declarations including
2,512 private declarations in 387 modules. Only `Quot.sound`,
`Classical.choice` and `propext` occurred.

The twenty earlier independent clients passed again. After checking the
twenty reviews and [the checkpoint](../../BranchPause.md), the reviewer
upheld the initial judgment. The existing embedding, partial inverses
and defining equations remain unchanged. No full inverse at a branch
point is used. Entire representatives of the numerator and denominator
still require nonvanishing along the chosen contours, division and
integration to recover general invariant germs. For example,
$1/(1-t^r)$ on the disc is invariant under $r$th roots of unity and
cannot arise from an entire function of the polynomial orbit map.

The remaining issues include analytic gluing and normality, ordinary
test forms and the identification of the prime components and Ricci
current across deeper strata. Retain the earlier support, compatibility,
order and isolation restrictions and the separate case of dimension
zero. The questions on pp. 6 and 8 are open. This result does not
establish (3.4), (3.16), Sun–Zhang 3.1 or 3.10 or the Xu–Zhang conclusions.
