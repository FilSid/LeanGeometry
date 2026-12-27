# RemovableSingularityLean changes · 2026-12-26

Base [lwmath/RemovableSingularity](https://github.com/lwmath/RemovableSingularity)
at `707c171f82c819c1fdc1cf8373f3be1ea1e0fc83`.
The [source map](SOURCE_MAP.json) preserves the original Lean source,
licence, README and toolchain byte for byte. The sole edited payload file
is `lakefile.toml`. It limits the library to the one selected entry,
sets `autoImplicit = false` and uses the commit resolved in the original
Mathlib lock. There are no declaration, visibility or proof changes.

## Application and overlap

The [client](../../test/LeanGeometryTests/AreaFormula.lean) squares on
the whole real line and on its negative and nonnegative parts. The
fibers have sizes zero, one and two at negative, zero and positive
values respectively. Restricting the target weight to the indicator of
(0, 1] gives integral two in both formulas. The halves have overlapping
target images. Assigning zero to both halves violates source disjointness.

[Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Jacobian.lean#L1184)
assumes injectivity in its change of variables theorem.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Function/AreaFormula/Multiplicity.lean)
covers arbitrary codimension in inner product spaces for Lipschitz maps
or on a locus with injective derivative. The square on the entire line
is outside both hypotheses. To compare on common ground, the client
applies both results to absolute value off zero with an arbitrary
measurable target weight. In equal dimension the geometric Jacobian
equals the absolute determinant and normalized Euclidean Hausdorff
measure equals volume. A constant weight on each fiber sums to that
weight times the counting measure of the fiber.

Run the [reproduction checks](UPSTREAM.md#reproduction) after changes.
Keep this single module opt-in. Remove its tests and root requirement
together with the lock change before retiring the package. A replacement
must recover the full count and chart statements with their original
hypotheses and pass the same tests.
