# GMT Foundations changes · 2026-12-26

Base [willmfeldman/gmt-foundations](https://github.com/willmfeldman/gmt-foundations)
at `bc1a40b12ff43e48f27b9bdb966a2fd89e05be71`.
The [source map](SOURCE_MAP.json) records two changed payload files.
Nine Lean files, the original toolchain, README, licence and third-party
notices are unchanged.

## One provider for the Lipschitz image bound

The original ten modules compiled alone. Importing the pinned Tau Ceti
Lipschitz module alongside them produced a duplicate declaration of
`LipschitzOnWith.euclideanHausdorffMeasure_image_le`.
[Basic.lean](GMTFoundations/GMT/Basic.lean) now publicly imports
`TauCeti.MeasureTheory.Measure.Haar.Lipschitz` and omits the local copy.
The original copyright and the change notice remain in the header.

The [original lemma](https://github.com/willmfeldman/gmt-foundations/blob/bc1a40b12ff43e48f27b9bdb966a2fd89e05be71/GMTFoundations/GMT/Basic.lean#L116-L122)
and the [shared lemma](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Measure/Haar/Lipschitz.lean#L63-L69)
apply to Borel extended metric spaces. Given a K-Lipschitz map on a set
and a natural dimension d, both bound the normalized Hausdorff measure
of the image by K to the power d times the measure of the set. Neither
requires the set to be measurable. The implicit arguments for the map
and constant occur in the opposite order. The explicit Lipschitz proof
is called `hf` in Tau Ceti and `h` upstream. All three uses in
`FlatPiece` and `Rectifiable` use dot notation and need no edits.
Fully explicit calls or named arguments must follow Tau Ceti's binders.
The [tangent entry](GMTFoundations/GMT/ApproxTangent.lean) depends on
these modules through `Rectifiable`.

## Package and validation

The local [Lake configuration](lakefile.toml) lists the ten precise
modules, retains the upstream Lean options and uses the exact root Git
pins for Mathlib and Tau Ceti. The original Mathlib release resolves to
the same commit. Omit the full-project description, release archive
preference and comparator target. Build from the selected source files.

Run the [reproduction checks](UPSTREAM.md#reproduction) including the
[tangent client](../../test/LeanGeometryTests/GMTTangent.lean). Preserve
the local finiteness assumption on compact subsets of the open region
and the almost-everywhere quantifier. To retire the selection, first
recover the application on the shared foundations. Revert the explicit
client, root requirement, lock and source records together. Keep the
single Tau Ceti provider throughout.
