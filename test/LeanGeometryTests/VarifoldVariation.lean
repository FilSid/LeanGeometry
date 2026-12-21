module

import LeanGeometry.Compat.Varifold.FirstVariation
import Mathlib.Util.AssertNoSorry

/-! Spatial weight, the zero singular part, stationarity and the PaperLib curvature interface. -/

open LeanGeometry LeanGeometry.GMT.Varifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} {U : Set E}
  {V : Measure (E × OpenGA.Grassmannian E m)} {H X : E → E}

-- Forget the plane and keep the position. Checking total mass alone misses a reflection.
example (μ : Measure E) :
    μ = weight V ↔ ∀ A : Set E, MeasurableSet A → μ A = V (Prod.fst ⁻¹' A) := by
  constructor
  · rintro rfl A hA
    exact weight_apply V hA
  · exact fun h ↦ Measure.ext fun A hA ↦ (h A hA).trans (weight_apply V hA).symm

variable [BorelSpace E]

example (hV : IsOn U V) (hX : IsTestFieldOn U X) :
    Integrable (GMT.Varifold.tangentialDivergence X) V :=
  hV.integrable_tangentialDivergence hX

example (h : HasFirstVariationDecompositionOn U V H 0 0) :
    HasMeanCurvatureOn U V H :=
  (hasFirstVariationDecompositionOn_zero_iff _).mp h

example {σ : Measure E} {ν : E → E} (h : HasFirstVariationDecompositionOn U V H σ ν) :
    HasLocallyBoundedFirstVariationOn U V :=
  h.locallyBounded

example (hU : IsOpen U) :
    GMT.Varifold.HasOrthogonalMeanCurvatureOn U (0 : Measure (E × OpenGA.Grassmannian E m)) 0 :=
  GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryOn_zero hU)

example (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H) :
    MeasureTheory.HasOrthogonalMeanCurvatureOn m U (Compat.toPaperLib V) H :=
  Compat.toPaperLib_curvature h

assert_no_sorry LeanGeometry.GMT.Varifold.weight_apply
assert_no_sorry LeanGeometry.GMT.Varifold.isStationaryOn_zero
assert_no_sorry LeanGeometry.Compat.measurable_position_projection
assert_no_sorry LeanGeometry.Compat.measurableEmbedding_position_projection
assert_no_sorry LeanGeometry.Compat.toPaperLib_apply
assert_no_sorry LeanGeometry.GMT.Varifold.IsOn.integrable_tangentialDivergence
assert_no_sorry LeanGeometry.GMT.Varifold.hasFirstVariationDecompositionOn_zero_iff
assert_no_sorry LeanGeometry.GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff
assert_no_sorry LeanGeometry.Compat.toPaperLib_firstVariation
assert_no_sorry LeanGeometry.Compat.toPaperLib_curvature
assert_no_sorry LeanGeometry.GMT.Varifold.HasFirstVariationDecompositionOn.locallyBounded
assert_no_sorry LeanGeometry.GMT.Varifold.HasMeanCurvatureOn.locallyBounded
