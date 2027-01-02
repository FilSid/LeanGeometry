module

public import LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate
public import LeanGeometry.Ilmanen1995.AnnularLocalCurvatureEstimate
public import LeanGeometry.Ilmanen1995.FlatDiskCounterexample
public import LeanGeometry.Ilmanen1995.Theorem3Range
public import LeanGeometry.Ilmanen1995.SharpSigned
public import LeanGeometry.Ilmanen1995.SignedFinite

/-! # Local curvature estimate for immersed surfaces

Ilmanen (1995), Theorem 3, equation (10). Use a proper immersion into
an open ball of radius `R > 1`. The material area ratio uses precisely
the radii in `[1,R]`. No flow is needed.

For `0 < ε ≤ 3`, `LeanGeometry.Ilmanen1995.theorem3_sharp_signed_Icc`
retains the signed curvature coefficient and allows an infinite right
side. Use `theorem3_sharp_real_Icc` with finite outer terms, or
`theorem3_sharp_Icc` for the nonnegative rearrangement with the
coefficient replaced by its positive part.

`theorem3_range_iff_Icc` characterizes the sharp uniform range.
`FlatDisk.AtRadius.theorem3_sharp_counterexamples` supplies actual
counterexamples to both inequalities for every `ε > 3`. The original
radius-two disk fails for `ε > 12`.

The earlier declarations for `0 < ε ≤ 1` are preserved, including
`correctedLocalCurvatureEstimate_of_smoothImmersion_Icc` and the
`(0,R]` version `correctedLocalCurvatureEstimate_of_smoothImmersion`.
-/
