module

import LeanGeometry.MeanCurvatureFlow.Brakke
import Mathlib.Util.AssertNoSorry

/-! Test both possible directions of a jump, without importing PaperLib. -/

open LeanGeometry.MeanCurvatureFlow MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ} {μ : ℝ → Measure E}

example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (x : E) (a : ℝ) :
    Brakke.IsIntegralBrakkeFlowOn m (Metric.ball x 1) (Icc a a) (fun _ ↦ 0) :=
  Brakke.zero_flow hm hd Metric.isOpen_ball ordConnected_Icc

example (h : Brakke.IsIntegralBrakkeFlowOn m U I μ) {a b : ℝ} (hi : Icc a b ⊆ I) :
    Brakke.IsIntegralBrakkeFlowOn m U (Icc a b) ((Iio b).indicator μ) ∧
      (Iio b).indicator μ b = 0 :=
  ⟨(h.mono ordConnected_Icc hi).drop b, by simp⟩

example {a b : ℝ} (hab : a < b) (hi : Icc a b ⊆ I) (hz : ∀ t ∈ Ico a b, μ t = 0)
    {φ : E × ℝ → ℝ} (hp : Brakke.IsTestOn U a b φ) (hb : 0 < ∫ x, φ (x, b) ∂μ b) :
    ¬ Brakke.IsIntegralBrakkeFlowOn m U I μ :=
  fun h ↦ hb.not_ge (h.no_creation hab hi hz hp)

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.empty_slice_integral
assert_no_sorry LeanGeometry.GMT.Varifold.IsIntegralOn.rectifiable
assert_no_sorry LeanGeometry.GMT.Varifold.isIntegralOn_zero
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.finite
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.mass_energy_lt_top
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.zero_flow
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.mono
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.no_creation
