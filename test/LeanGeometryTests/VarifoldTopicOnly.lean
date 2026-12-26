module

import LeanGeometry.GMT.Varifold
import Mathlib.Util.AssertNoSorry

/-! One topic import supplies the open-set theory and the older surface theorem. -/
open LeanGeometry.GMT.Varifold MeasureTheory

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E}
    {V : Measure (E × OpenGA.Grassmannian E m)}
    (hi : IsIntegralOn U V) (hs : IsStationaryOn U V) :
    IsRectifiableOn U V ∧ HasOrthogonalMeanCurvatureOn U V 0 ∧ weight V Uᶜ = 0 :=
  ⟨hi.rectifiable, hasOrthogonalMeanCurvatureOn_zero_iff.mpr hs, hs.1.2.1⟩

assert_no_sorry LeanGeometry.GMT.Varifold.IsIntegralOn.rectifiable
assert_no_sorry LeanGeometry.GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.isIntegralSurfaceVarifold
