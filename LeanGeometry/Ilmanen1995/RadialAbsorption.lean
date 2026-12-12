module

public import LeanGeometry.Ilmanen1995.RadialIntegration
public import LeanGeometry.Ilmanen1995.RadialCutoff
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated radial cutoff errors in Ilmanen's local estimate -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ENNReal

/-- Integrate the radial boundary error in (14). On the annulus the quadratic
profile is `((R - ρ) / (R - 1)) ^ 2` and its descending slope has magnitude
`2 * (R - ρ) / (R - 1) ^ 2`. The estimated error includes only this annulus. -/
public theorem lintegral_radial_cutoff_error_le {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ a : P → ℝ) (hρ : Measurable ρ)
    {R D ε : ℝ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ S : ℝ, 0 < S → S ≤ R →
      μ {x | ρ x < S} ≤ ENNReal.ofReal (Real.pi * D * S ^ 2)) :
    let A := ρ ⁻¹' Ico 1 R
    (∫⁻ x in A, ENNReal.ofReal
      (4 * (2 * (R - ρ x) / (R - 1) ^ 2) * (a x + (ρ x)⁻¹)) ∂μ) ≤
      ENNReal.ofReal ε * (∫⁻ x in A, ENNReal.ofReal
        (((R - ρ x) / (R - 1)) ^ 2 * (a x) ^ 2) ∂μ) +
        ENNReal.ofReal (24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2)) := by
  dsimp only
  let A := ρ ⁻¹' Ico 1 R
  let d := R - 1
  let c := 16 / (ε * d ^ 2)
  let b := 8 / d ^ 2
  let q (x : P) : ℝ≥0∞ := ENNReal.ofReal (((R - ρ x) / d) ^ 2 * (a x) ^ 2)
  let w (x : P) : ℝ≥0∞ := ENNReal.ofReal ((R - ρ x) / ρ x)
  have hd : 0 < d := sub_pos.mpr hR
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hεd : 0 < ε * d ^ 2 := mul_pos hε (sq_pos_of_pos hd)
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hNm : Measurable w := by unfold w; exact ((measurable_const.sub hρ).div hρ).ennreal_ofReal
  have hpoint (x : P) (hx : x ∈ A) :
      ENNReal.ofReal (4 * (2 * (R - ρ x) / d ^ 2) * (a x + (ρ x)⁻¹)) ≤
        (ENNReal.ofReal b * w x + ENNReal.ofReal c) + ENNReal.ofReal ε * q x := by
    have hρpos : 0 < ρ x := zero_lt_one.trans_le hx.1
    have hs : 0 < R - ρ x := sub_pos.mpr hx.2
    have hφ : 0 < ((R - ρ x) / d) ^ 2 := sq_pos_of_pos (div_pos hs hd)
    have hw : 0 ≤ (R - ρ x) / ρ x := div_nonneg hs.le hρpos.le
    have hEq : 4 * (2 * (R - ρ x) / d ^ 2) ^ 2 / (ε * ((R - ρ x) / d) ^ 2) = c := by
      unfold c
      field_simp [hε.ne', hd.ne', hs.ne']
      ring
    have hYoung := cutoff_curvature_young (mul_pos hε hφ) (2 * (R - ρ x) / d ^ 2) (a x)
    rw [hEq] at hYoung
    have hAlgebra : 4 * (2 * (R - ρ x) / d ^ 2) * (ρ x)⁻¹ = b * ((R - ρ x) / ρ x) := by
      unfold b
      ring
    have hq₀ : 0 ≤ ((R - ρ x) / d) ^ 2 * (a x) ^ 2 := mul_nonneg hφ.le (sq_nonneg _)
    dsimp only [w, q]
    rw [← ENNReal.ofReal_mul hb₀, ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_add (mul_nonneg hb₀ hw) hc₀,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hb₀ hw) hc₀) (mul_nonneg hε.le hq₀)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add, hAlgebra]
    linarith only [hYoung, mul_assoc ε (((R - ρ x) / d) ^ 2) ((a x) ^ 2)]
  have hAmeas : MeasurableSet A := hρ measurableSet_Ico
  have hI := lintegral_mono_ae (μ := μ.restrict A)
    ((ae_restrict_mem hAmeas).mono hpoint)
  have hTerm : Measurable (fun x ↦ ENNReal.ofReal b * w x) := measurable_const.mul hNm
  have hTerms : Measurable (fun x ↦ ENNReal.ofReal b * w x + ENNReal.ofReal c) :=
    hTerm.add measurable_const
  rw [lintegral_add_left hTerms (fun x ↦ ENNReal.ofReal ε * q x),
    lintegral_add_left hTerm (fun _ ↦ ENNReal.ofReal c), lintegral_const_mul _ hNm,
    lintegral_const, Measure.restrict_apply_univ, lintegral_const_mul' _ q ENNReal.ofReal_ne_top] at hI
  have hwBound : (∫⁻ x in A, w x ∂μ) ≤ ENNReal.ofReal (Real.pi * D * R * d) :=
    lintegral_annulus_radial_weight_le μ ρ hρ hR (mul_nonneg Real.pi_pos.le hD) hArea
  have hMass : μ A ≤ ENNReal.ofReal (Real.pi * D * R ^ 2) :=
    (measure_mono (fun _ (hx : _ ∈ A) ↦ hx.2)).trans (hArea R hR₀ le_rfl)
  have hbEq : b * (Real.pi * D * R * d) = 8 * Real.pi * D * R / d := by
    unfold b
    field_simp [hd.ne']
  have hcEq : c * (Real.pi * D * R ^ 2) = 16 * Real.pi * D * R ^ 2 / (ε * d ^ 2) := by
    unfold c
    ring
  have hEpsR : ε ≤ R / d := hε₁.trans ((le_div_iff₀ hd).mpr (by dsimp [d]; linarith))
  have hcost :
      ENNReal.ofReal b * (∫⁻ x in A, w x ∂μ) + ENNReal.ofReal c * μ A ≤
        ENNReal.ofReal (24 * Real.pi * D * R ^ 2 / (ε * d ^ 2)) := calc
    _ ≤ ENNReal.ofReal b * ENNReal.ofReal (Real.pi * D * R * d) +
        ENNReal.ofReal c * ENNReal.ofReal (Real.pi * D * R ^ 2) :=
      add_le_add (mul_le_mul_right hwBound _) (mul_le_mul_right hMass _)
    _ = ENNReal.ofReal (8 * Real.pi * D * R / d + 16 * Real.pi * D * R ^ 2 / (ε * d ^ 2)) := by
      rw [← ENNReal.ofReal_mul hb₀, ← ENNReal.ofReal_mul hc₀, hbEq, hcEq, ENNReal.ofReal_add]
      · positivity
      · positivity
    _ ≤ _ := ENNReal.ofReal_le_ofReal (cutoff_remainder_le hR hD hε hEpsR)
  rw [add_comm] at hI
  exact hI.trans (add_le_add_right hcost _)

/-- A bound for parameters in `(0, 1]` implies the corresponding bound with
the error denominator truncated at one for every positive parameter. The
constant term may have either sign. -/
public theorem curvature_bound_min_one_of_small_parameter {A B C : ℝ} (hA : 0 ≤ A)
    (hSmall : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) * A ≤ B + C / ε)
    {ε : ℝ} (hε : 0 < ε) : (1 - ε) * A ≤ B + C / min ε 1 := by
  by_cases hε₁ : ε ≤ 1
  · rw [min_eq_left hε₁]
    exact hSmall ε hε hε₁
  · have h₁ : 1 ≤ ε := (not_le.mp hε₁).le
    rw [min_eq_right h₁]
    have hRhs : 0 ≤ B + C / 1 := by
      simpa only [sub_self, zero_mul] using hSmall 1 zero_lt_one le_rfl
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hA).trans hRhs

end LeanGeometry.Ilmanen1995
