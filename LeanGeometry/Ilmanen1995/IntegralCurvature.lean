module

public import LeanGeometry.Huisken1990.Gaussian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian localization and time averaging for the integral curvature estimate -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- For a surface on the backward cylinder of spatial radius `2 * r` and
time length `r ^ 2`, the pole one squared radius after the end time gives
a uniform lower bound on the Gaussian density. -/
public theorem backwardGaussian_two_lower_on_cylinder {E : Type*} [NormedAddCommGroup E]
    {r s t : ℝ} (hr : 0 < r) (hs : s ∈ Icc (t - r ^ 2) t) {x : E} (hx : ‖x‖ ≤ 2 * r) :
    (8 * Real.pi * Real.exp 1 * r ^ 2)⁻¹ ≤ Huisken1990.backwardGaussian 2 (t + r ^ 2) x s := by
  let τ := t + r ^ 2 - s
  have hτr : r ^ 2 ≤ τ := by dsimp only [τ]; linarith only [hs.2]
  have hτ : 0 < τ := lt_of_lt_of_le (sq_pos_of_pos hr) hτr
  have hτ₂ : τ ≤ 2 * r ^ 2 := by dsimp only [τ]; linarith only [hs.1]
  have hExponent : -1 ≤ -‖x‖ ^ 2 / (4 * τ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hτr, pow_le_pow_left₀ (norm_nonneg x) hx 2]
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  rw [Huisken1990.backwardGaussian, hdim, Real.rpow_neg_one]
  calc
    _ = (4 * Real.pi * (2 * r ^ 2))⁻¹ * Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp
      norm_num
    _ ≤ (4 * Real.pi * τ)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * τ)) := by
      exact mul_le_mul (inv_anti₀ (by positivity : 0 < 4 * Real.pi * τ)
        (mul_le_mul_of_nonneg_left hτ₂ (by positivity)))
        (Real.exp_le_exp.mpr hExponent) (Real.exp_pos _).le (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Resolve the mean curvature into the Gaussian defect and the normal
position term. The time margin bounds the latter by `r⁻¹`. -/
public theorem norm_mean_sq_le_backwardGaussian_defect
    {r s t : ℝ} (hr : 0 < r) (hs : s ∈ Icc (t - r ^ 2) t)
    {x N : E} (hx : ‖x‖ ≤ 2 * r) (hN : ‖N‖ ≤ ‖x‖) (H : E) :
    ‖H‖ ^ 2 ≤ (16 * Real.pi * Real.exp 1 * r ^ 2) *
      (Huisken1990.backwardGaussian 2 (t + r ^ 2) x s *
        ‖H + (2 * (t + r ^ 2 - s))⁻¹ • N‖ ^ 2) + 2 * (r ^ 2)⁻¹ := by
  let τ := t + r ^ 2 - s
  let v := (2 * τ)⁻¹ • N
  have hτr : r ^ 2 ≤ τ := by dsimp only [τ]; linarith only [hs.2]
  have hτ : 0 < τ := lt_of_lt_of_le (sq_pos_of_pos hr) hτr
  have hv : ‖v‖ ≤ r⁻¹ := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (inv_mul_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2 * r := hN.trans hx
      _ = 2 * r ^ 2 * r⁻¹ := by field_simp
      _ ≤ 2 * τ * r⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτr (by norm_num)) (by positivity)
  have hnorm : ‖H‖ ≤ ‖H + v‖ + r⁻¹ := by
    simpa only [add_sub_cancel_right] using
      (norm_sub_le (H + v) v).trans (add_le_add_right hv _)
  have hWeight : 1 ≤ (8 * Real.pi * Real.exp 1 * r ^ 2) *
      Huisken1990.backwardGaussian 2 (t + r ^ 2) x s := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mp
      (backwardGaussian_two_lower_on_cylinder hr hs hx)
  calc
    _ ≤ (‖H + v‖ + r⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ 2 * ‖H + v‖ ^ 2 + 2 * (r ^ 2)⁻¹ := by
      rw [← inv_pow]
      nlinarith only [sq_nonneg (‖H + v‖ - r⁻¹)]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hWeight (sq_nonneg ‖H + v‖)
      dsimp only [v, τ] at h
      linarith only [h]

/-- The spatial Gaussian localization and time averaging require
integrability of the full-space defect only at almost every time. -/
public theorem average_mean_sq_le_of_gaussian_dissipation_ae
    {P : Type*} [MeasurableSpace P] {r t D G : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (μ : ℝ → Measure P) (B : ℝ → Set P) (X N H : ℝ → P → E)
    (hB : ∀ s ∈ Icc (t - r ^ 2) t, MeasurableSet (B s))
    (hX : ∀ s ∈ Icc (t - r ^ 2) t, ∀ p ∈ B s, ‖X s p‖ ≤ 2 * r)
    (hN : ∀ s ∈ Icc (t - r ^ 2) t, ∀ p ∈ B s, ‖N s p‖ ≤ ‖X s p‖)
    (hMass : ∀ s ∈ Icc (t - r ^ 2) t, μ s (B s) ≤ ENNReal.ofReal (D * r ^ 2)) :
    let w := fun s p ↦ Huisken1990.backwardGaussian 2 (t + r ^ 2) (X s p) s *
      ‖H s p + (2 * (t + r ^ 2 - s))⁻¹ • N s p‖ ^ 2
    (∀ s ∈ Icc (t - r ^ 2) t, IntegrableOn (fun p ↦ ‖H s p‖ ^ 2) (B s) (μ s)) →
    (∀ᵐ s ∂(volume.restrict (Icc (t - r ^ 2) t)), Integrable (w s) (μ s)) →
    IntervalIntegrable (fun s ↦ ∫ p in B s, ‖H s p‖ ^ 2 ∂μ s) volume (t - r ^ 2) t →
    IntervalIntegrable (fun s ↦ ∫ p, w s p ∂μ s) volume (t - r ^ 2) t →
    (∫ s in (t - r ^ 2)..t, (∫ p, w s p ∂μ s)) ≤ G →
    (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, (∫ p in B s, ‖H s p‖ ^ 2 ∂μ s)) ≤
      16 * Real.pi * Real.exp 1 * G + 2 * D := by
  intro w hHi hWi hHt hWt hG
  have hr2 : 0 < r ^ 2 := by positivity
  let c := 16 * Real.pi * Real.exp 1 * r ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hSlice : ∀ᵐ s ∂(volume.restrict (Icc (t - r ^ 2) t)),
      (∫ p in B s, ‖H s p‖ ^ 2 ∂μ s) ≤ c * (∫ p, w s p ∂μ s) + 2 * D := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hWi] with s hs hws
    have hτ : s < t + r ^ 2 := by linarith [hs.2]
    have hWpos : 0 ≤ᵐ[μ s] w s := ae_of_all _ fun p ↦
      mul_nonneg (Huisken1990.backwardGaussian_pos 2 hτ (X s p)).le (sq_nonneg _)
    have hFinite : μ s (B s) ≠ ⊤ := ne_of_lt ((hMass s hs).trans_lt ENNReal.ofReal_lt_top)
    have hReal : (μ s).real (B s) ≤ D * r ^ 2 := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hD (sq_nonneg r))]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass s hs)
    have hwi : IntegrableOn (fun p ↦ c * w s p) (B s) (μ s) :=
      (hws.integrableOn).const_mul c
    have hci : IntegrableOn (fun _ : P ↦ 2 * (r ^ 2)⁻¹) (B s) (μ s) :=
      integrableOn_const hFinite
    calc
      (∫ p in B s, ‖H s p‖ ^ 2 ∂μ s) ≤
          ∫ p in B s, (c * w s p + 2 * (r ^ 2)⁻¹) ∂μ s :=
        setIntegral_mono_on (hHi s hs) (hwi.add hci) (hB s hs)
          (fun p hp ↦ norm_mean_sq_le_backwardGaussian_defect hr hs (hX s hs p hp)
            (hN s hs p hp) (H s p))
      _ = c * (∫ p in B s, w s p ∂μ s) + (μ s).real (B s) * (2 * (r ^ 2)⁻¹) := by
        rw [MeasureTheory.integral_add hwi hci, MeasureTheory.integral_const_mul,
          setIntegral_const, smul_eq_mul]
      _ ≤ c * (∫ p, w s p ∂μ s) + (D * r ^ 2) * (2 * (r ^ 2)⁻¹) :=
        add_le_add (mul_le_mul_of_nonneg_left (setIntegral_le_integral hws hWpos) hc)
          (mul_le_mul_of_nonneg_right hReal (by positivity))
      _ = _ := by
        congr 1
        field_simp [hr.ne']
  have htime : t - r ^ 2 ≤ t := sub_le_self _ hr2.le
  have hS := intervalIntegral.integral_mono_ae_restrict htime hHt
    ((hWt.const_mul c).add intervalIntegrable_const) hSlice
  rw [intervalIntegral.integral_add (hWt.const_mul c) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_sub_cancel,
    smul_eq_mul] at hS
  calc
    _ ≤ (r ^ 2)⁻¹ * (c * (∫ s in (t - r ^ 2)..t, (∫ p, w s p ∂μ s)) + r ^ 2 * (2 * D)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 16 * Real.pi * Real.exp 1 * (∫ s in (t - r ^ 2)..t, (∫ p, w s p ∂μ s)) + 2 * D := by
      dsimp [c]
      field_simp [hr.ne']
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hG (by positivity)) le_rfl

/-- Integrate the small-parameter slice inequality on the time window.
For larger parameters the desired left side is nonpositive. -/
public theorem average_curvature_le_of_small_parameter_slice
    {r t g Q K ε : ℝ} {A H₂ : ℝ → ℝ}
    (hr : 0 < r) (hg : 0 ≤ g) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hA : IntervalIntegrable A volume (t - r ^ 2) t)
    (hHt : IntervalIntegrable H₂ volume (t - r ^ 2) t)
    (hA₀ : ∀ s ∈ Icc (t - r ^ 2) t, 0 ≤ A s)
    (hSlice : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s ∈ Icc (t - r ^ 2) t,
      (1 - δ) * A s ≤ H₂ s + (8 * Real.pi * g + 96 * Real.pi * Q / δ))
    (hMean : (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, H₂ s) ≤ K)
    (hε : 0 < ε) :
    (1 - ε) * (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s) ≤
      8 * Real.pi * g + (K + 96 * Real.pi * Q) / ε := by
  have hr2 := sq_pos_of_pos hr
  have ht := sub_le_self t hr2.le
  by_cases hε₁ : ε ≤ 1
  · have hi := intervalIntegral.integral_mono_on ht (hA.const_mul (1 - ε))
      (hHt.add intervalIntegrable_const) (hSlice ε hε hε₁)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hHt intervalIntegrable_const,
      intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hi
    have hi' := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr2.le)
    rw [mul_add, ← mul_assoc (r ^ 2)⁻¹ (r ^ 2), inv_mul_cancel₀ hr2.ne', one_mul] at hi'
    have hKe : K ≤ K / ε := (le_div_iff₀ hε).mpr
      ((mul_le_mul_of_nonneg_left hε₁ hK).trans_eq (mul_one _))
    rw [add_div]
    linarith only [hMean, hi', hKe]
  · have hAavg := intervalIntegral.integral_nonneg (μ := volume) ht hA₀
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hε₁).le)
        (inv_nonneg.mpr hr2.le)) hAavg) (by positivity)

end LeanGeometry.Ilmanen1995
