module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial integration for the local Gauss–Bonnet estimate

This is the layer-cake calculation after (14) in Ilmanen (1995).
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Filter
open scoped ENNReal Interval

/-- The quadratic bound on the measure of radial sublevel sets gives the
annular term in Ilmanen's estimate. The paper uses `C = π * D′`. -/
public theorem lintegral_annulus_radial_weight_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ρ : α → ℝ) (hρ : Measurable ρ) {R C : ℝ} (hR : 1 < R)
    (hC : 0 ≤ C) (hArea : ∀ S, 0 < S → S ≤ R → μ {x | ρ x < S} ≤ ENNReal.ofReal (C * S ^ 2)) :
    (∫⁻ x in ρ ⁻¹' Ico 1 R, ENNReal.ofReal ((R - ρ x) / ρ x) ∂μ) ≤
      ENNReal.ofReal (C * R * (R - 1)) := by
  let A := ρ ⁻¹' Ico 1 R
  let f := A.indicator (fun x ↦ (R - ρ x) / ρ x)
  have hA : MeasurableSet A := hρ measurableSet_Ico
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hT : 0 ≤ R - 1 := sub_nonneg.mpr hR.le
  have hf : Measurable f := ((measurable_const.sub hρ).div hρ).indicator hA
  have hfnonneg (x : α) : 0 ≤ f x := by
    by_cases hx : x ∈ A
    · have hx' : 1 ≤ ρ x ∧ ρ x < R := hx
      dsimp only [f]
      rw [indicator_of_mem hx]
      exact div_nonneg (sub_nonneg.mpr hx'.2.le) (zero_le_one.trans hx'.1)
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hfmax (x : α) : f x ≤ R - 1 := by
    by_cases hx : x ∈ A
    · have hx' : 1 ≤ ρ x ∧ ρ x < R := hx
      dsimp only [f]
      rw [indicator_of_mem hx, div_le_iff₀ (zero_lt_one.trans_le hx'.1)]
      nlinarith only [mul_le_mul_of_nonneg_left hx'.1 hRpos.le]
    · simpa only [f, indicator_of_notMem hx] using hT
  let g (u : ℝ) := C * R ^ 2 / (u + 1) ^ 2
  have hLevel (u : ℝ) (hu : 0 < u) :
      μ {x | u < f x} ≤ (Ioc 0 (R - 1)).indicator (fun t ↦ ENNReal.ofReal (g t)) u := by
    by_cases hb : u ≤ R - 1
    · rw [indicator_of_mem (show u ∈ Ioc 0 (R - 1) from ⟨hu, hb⟩)]
      have hup : 0 < u + 1 := by positivity
      have hsubset : {x | u < f x} ⊆ {x | ρ x < R / (u + 1)} := by
        intro x hxu
        change u < f x at hxu
        have hx : x ∈ A := by
          by_contra h
          dsimp only [f] at hxu
          rw [indicator_of_notMem h] at hxu
          exact (not_lt_of_ge hu.le) hxu
        have hx' : 1 ≤ ρ x ∧ ρ x < R := hx
        dsimp only [f] at hxu
        rw [indicator_of_mem hx, lt_div_iff₀ (zero_lt_one.trans_le hx'.1)] at hxu
        change ρ x < R / (u + 1)
        rw [lt_div_iff₀ hup]
        nlinarith only [hxu]
      suffices h : μ {x | ρ x < R / (u + 1)} ≤ ENNReal.ofReal (g u) from
        (measure_mono hsubset).trans h
      have hUpper : R / (u + 1) ≤ R := by
        rw [div_le_iff₀ hup]
        nlinarith only [mul_nonneg hRpos.le hu.le]
      simpa only [g, div_pow, mul_div_assoc] using hArea (R / (u + 1)) (div_pos hRpos hup) hUpper
    · have hEmpty : {x | u < f x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hb ((le_of_lt hx).trans (hfmax x))
      simp only [hEmpty, measure_empty, zero_le]
  have hIndicator : (fun x ↦ ENNReal.ofReal (f x)) =
      A.indicator (fun x ↦ ENNReal.ofReal ((R - ρ x) / ρ x)) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx]
    · simp only [f, indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hg (u : ℝ) (hu : u ∈ uIcc 0 (R - 1)) :
      HasDerivAt (fun t : ℝ ↦ -(C * R ^ 2) / (t + 1)) (g u) u := by
    rw [uIcc_of_le hT] at hu
    have hup : 0 < u + 1 := by have := hu.1; positivity
    convert (hasDerivAt_const u (-(C * R ^ 2))).div ((hasDerivAt_id u).add_const (1 : ℝ))
      hup.ne' using 1
    · rfl
    · simp only [g, id_eq, zero_mul, mul_one, zero_sub, neg_neg]
  have hgInt : IntervalIntegrable g volume 0 (R - 1) := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.div ?_ ?_
    · exact ((continuous_id.add continuous_const).pow 2).continuousOn
    · intro u hu
      rw [uIcc_of_le hT] at hu
      have hup : 0 < u + 1 := by have := hu.1; positivity
      exact pow_ne_zero _ hup.ne'
  have hIntegral : (∫ u in 0..(R - 1), g u) = C * R * (R - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgInt]
    rw [sub_add_cancel, zero_add, div_one]
    field_simp [hRpos.ne']
    ring
  change (∫⁻ x in A, ENNReal.ofReal ((R - ρ x) / ρ x) ∂μ) ≤ _
  rw [← lintegral_indicator hA, ← hIndicator,
    lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hfnonneg) hf.aemeasurable]
  calc
    _ ≤ ∫⁻ u in Ioi 0, (Ioc 0 (R - 1)).indicator (fun t ↦ ENNReal.ofReal (g t)) u := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hLevel u hu
    _ = ∫⁻ u in Ioc 0 (R - 1), ENNReal.ofReal (g u) := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    _ = ENNReal.ofReal (C * R * (R - 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgInt.1, ← intervalIntegral.integral_of_le hT, hIntegral]
      exact Eventually.of_forall fun u ↦ div_nonneg (mul_nonneg hC (sq_nonneg _)) (sq_nonneg _)

end LeanGeometry.Ilmanen1995
