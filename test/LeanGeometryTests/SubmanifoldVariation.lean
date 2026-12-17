module

import LeanGeometry.Geometry.Submanifold.Variation
import Mathlib.Util.AssertNoSorry

/-! Apply the cutoff identity to an arbitrary field before choosing a flow. -/
open LeanGeometry.Huisken1990 LeanGeometry.Ilmanen1995
open LeanGeometry.GMT.MeanCurvatureFlow MeasureTheory
open scoped ContDiff InnerProductSpace

example {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {U : Set X} (hU : IsOpen U) {F Y : X → E}
    (hF : ContDiffOn ℝ 2 F U) (hY : ContDiffOn ℝ 1 Y U)
    (hframe : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    (∫ x, χ x * (surfaceDensity F e x *
      (chartTangentDivergence F e Y x + ⟪chartMeanCurvatureVector F e x, Y x⟫_ℝ)) ∂μ) =
      -(∫ x, surfaceDensity F e x * ⟪chartGradient F e χ x, Y x⟫_ℝ ∂μ) :=
  firstVariation_material_with_cutoff μ e hU hF hY hframe hχ hc hs

assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.firstVariation_material_with_cutoff
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.hasDerivAt_integral_chartArea_of_vector_velocity
