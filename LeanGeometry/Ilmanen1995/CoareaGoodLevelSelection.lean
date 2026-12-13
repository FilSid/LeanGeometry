module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # A positive measure set of levels below a strict energy budget -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal

/-- If the integral on a measurable window is strictly below its
constant threshold budget, a positive measure set of levels is below
that threshold. One can therefore impose any almost-everywhere
regularity condition at the same chosen level. -/
public theorem measure_pos_lt_of_lintegral_lt_mul_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U : Set X} (hU : MeasurableSet U) {f : X → ℝ≥0∞} {a : ℝ≥0∞}
    (hBudget : (∫⁻ x in U, f x ∂μ) < a * μ U) :
    0 < μ (U ∩ {x | f x < a}) := by
  by_contra! hn
  have hZero : (μ.restrict U) {x | f x < a} = 0 := by
    rw [Measure.restrict_apply' hU, inter_comm]
    exact nonpos_iff_eq_zero.mp hn
  have hLower : ∀ᵐ x ∂μ.restrict U, a ≤ f x := by
    rw [ae_iff]
    simpa only [not_le] using hZero
  have hInt := lintegral_mono_ae hLower
  rw [lintegral_const, Measure.restrict_apply_univ] at hInt
  exact hBudget.not_ge hInt

/-- Choose a level below the strict budget satisfying an almost-everywhere
predicate in the same window. -/
public theorem exists_lt_of_lintegral_lt_mul_measure_of_ae
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U : Set X} (hU : MeasurableSet U) {f : X → ℝ≥0∞} {a : ℝ≥0∞}
    (hBudget : (∫⁻ x in U, f x ∂μ) < a * μ U)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ.restrict U, P x) :
    ∃ x ∈ U, P x ∧ f x < a := by
  have hExists : ∃ᶠ x in ae (μ.restrict U), f x < a := by
    by_contra hn
    have hZero := ae_iff.mp (not_frequently.mp hn)
    rw [Measure.restrict_apply' hU, inter_comm] at hZero
    exact (measure_pos_lt_of_lintegral_lt_mul_measure μ hU hBudget).ne' (by simpa only [not_not] using hZero)
  exact (hExists.and_eventually ((ae_restrict_mem hU).and hP)).exists.imp
    fun _ h ↦ ⟨h.2.1,h.2.2,h.1⟩

end LeanGeometry.Ilmanen1995
