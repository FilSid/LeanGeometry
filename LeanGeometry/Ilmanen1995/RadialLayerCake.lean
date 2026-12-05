module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrating compact radial cuts against the quadratic profile -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace LeanGeometry.Ilmanen1995

/-- The radial profile used after (14) in Ilmanen's proof. -/
noncomputable def radialCutoff (R s : ℝ) : ℝ :=
  if s ≤ 1 then 1 else if s < R then ((R - s) / (R - 1)) ^ 2 else 0

theorem measurable_radialCutoff (R : ℝ) : Measurable (radialCutoff R) := by
  unfold radialCutoff
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

theorem radialCutoff_nonneg (R s : ℝ) : 0 ≤ radialCutoff R s := by
  unfold radialCutoff
  split
  · exact zero_le_one
  · split
    · exact sq_nonneg _
    · exact le_rfl

/-- For a positive cutoff level at most one, its closed superlevel is exactly
the closed radial cut at the indicated radius. -/
theorem le_radialCutoff_iff {R s u : ℝ} (hR : 1 < R) (hu : u ∈ Ioc (0 : ℝ) 1) :
    u ≤ radialCutoff R s ↔ s ≤ R - (R - 1) * Real.sqrt u := by
  have hd : 0 < R - 1 := sub_pos.mpr hR
  have hsu : Real.sqrt u ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu.2
  have hcut₁ : 1 ≤ R - (R - 1) * Real.sqrt u := by
    have h := mul_le_mul_of_nonneg_left hsu hd.le
    linarith only [h]
  have hcut₂ : R - (R - 1) * Real.sqrt u < R :=
    sub_lt_self _ (mul_pos hd (Real.sqrt_pos.mpr hu.1))
  by_cases hs₁ : s ≤ 1
  · simp only [radialCutoff, ite_eq_left hs₁]
    exact iff_of_true hu.2 (hs₁.trans hcut₁)
  · by_cases hsR : s < R
    · simp only [radialCutoff, ite_eq_right hs₁, ite_eq_left hsR]
      nth_rw 1 [← Real.sq_sqrt hu.1.le]
      rw [sq_le_sq₀ (Real.sqrt_nonneg u) (div_nonneg (sub_nonneg.mpr hsR.le) hd.le),
        le_div_iff₀ hd]
      exact ⟨fun h ↦ by linarith only [h, mul_comm (Real.sqrt u) (R - 1)],
        fun h ↦ by linarith only [h, mul_comm (Real.sqrt u) (R - 1)]⟩
    · simp only [radialCutoff, ite_eq_right hs₁, ite_eq_right hsR]
      exact iff_of_false hu.1.not_ge ((hcut₂.trans_le (not_lt.mp hsR)).not_ge)

/-- The quadratic profile is at most one. -/
theorem radialCutoff_le_one {R : ℝ} (hR : 1 < R) (s : ℝ) : radialCutoff R s ≤ 1 := by
  unfold radialCutoff
  split
  · exact le_rfl
  · rename_i hs
    split
    · rename_i hsR
      have hd : 0 < R - 1 := sub_pos.mpr hR
      have hx : (R - s) / (R - 1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hs])
      simpa only [one_pow] using (sq_le_sq₀ (div_nonneg (sub_nonneg.mpr hsR.le) hd.le)
        zero_le_one).mpr hx
    · exact zero_le_one

/-- The cutoff level parameter preserves null exceptional sets of radial
values in the direction needed for layer cake. This uses the smooth quadratic
profile on the annulus and includes the endpoint level one. -/
theorem volume_cutoffLevels_eq_zero_of_null_radii {R : ℝ} (hR : 1 < R)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {u ∈ Ioc (0 : ℝ) 1 | R - (R - 1) * Real.sqrt u ∈ N} = 0 := by
  let ψ : ℝ → ℝ := fun s ↦ ((R - s) / (R - 1)) ^ 2
  have hd : (R - 1 : ℝ) ≠ 0 := (sub_pos.mpr hR).ne'
  have hdiff : Differentiable ℝ ψ := by
    simp only [ψ, div_eq_mul_inv]
    fun_prop
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff.differentiableOn hN)
  rintro u ⟨hu, huN⟩
  refine ⟨_, huN, ?_⟩
  dsimp only [ψ]
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ hd, Real.sq_sqrt hu.1.le]

/-- Layer cake for a curvature energy weighted by the radial profile. The
inner integral uses the actual material sublevel set and can be infinite. -/
theorem lintegral_radialCutoff_mul_eq_lintegral_cuts
    {P : Type*} [MeasurableSpace P] (μ : Measure P) {ρ : P → ℝ} (hρ : Measurable ρ)
    {R : ℝ} (hR : 1 < R) {w : P → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, w x * ENNReal.ofReal (radialCutoff R (ρ x)) ∂μ) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ x in {x | ρ x ≤ R - (R - 1) * Real.sqrt u}, w x ∂μ := by
  let φ := radialCutoff R ∘ ρ
  let ν := μ.withDensity w
  let g (u : ℝ) := ν {x | u ≤ φ x}
  have hφ : Measurable φ := (measurable_radialCutoff R).comp hρ
  have e1 : (∫⁻ x, w x * ENNReal.ofReal (φ x) ∂μ) = ∫⁻ x, ENNReal.ofReal (φ x) ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul _ hw hφ.ennreal_ofReal).symm
  change (∫⁻ x, w x * ENNReal.ofReal (φ x) ∂μ) = _
  have hφ₀ : 0 ≤ᵐ[ν] φ := Filter.Eventually.of_forall fun x ↦ radialCutoff_nonneg R (ρ x)
  rw [e1, lintegral_eq_lintegral_meas_le ν hφ₀ hφ.aemeasurable]
  change (∫⁻ u in Ioi 0, g u) = _
  have hg0 (u : ℝ) (hu : 1 < u) : g u = 0 := by
    have he : {x | u ≤ φ x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ hu.not_ge (hx.trans (radialCutoff_le_one hR (ρ x)))
    simp only [g, he, measure_empty]
  have hgInd : ∀ u ∈ Ioi (0 : ℝ), g u = (Ioc (0 : ℝ) 1).indicator g u := by
    intro u hu
    by_cases h : u ≤ 1
    · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, h⟩)]
    · rw [indicator_of_notMem, hg0 u (not_le.mp h)]
      exact fun hu' ↦ h hu'.2
  calc
    _ = ∫⁻ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator g u :=
      setLIntegral_congr_fun measurableSet_Ioi hgInd
    _ = ∫⁻ u in Ioc (0 : ℝ) 1, g u := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have he : {x | u ≤ φ x} = {x | ρ x ≤ R - (R - 1) * Real.sqrt u} := by
        ext x
        exact le_radialCutoff_iff hR hu
      unfold g ν
      rw [he, withDensity_apply _ (measurableSet_le hρ measurable_const)]

end LeanGeometry.Ilmanen1995
