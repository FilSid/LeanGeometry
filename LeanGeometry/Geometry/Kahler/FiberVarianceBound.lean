module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # Integrated curvature cost from a pointwise square estimate

The estimate uses only nonnegativity and integrability of the two
energy densities. They may vanish, and the measure may be infinite.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Filter

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pointwise Cauchy inequality gives the corresponding inequality
for the integrals. No division by either density is needed. -/
theorem norm_integral_sq_le_mul_of_ae {R B : X → ℝ} {T : X → E}
    (hR : Integrable R μ) (hB : Integrable B μ)
    (hr : ∀ᵐ x ∂μ, 0 ≤ R x) (hb : ∀ᵐ x ∂μ, 0 ≤ B x)
    (h : ∀ᵐ x ∂μ, ‖T x‖ ^ 2 ≤ R x * B x) :
    ‖∫ x, T x ∂μ‖ ^ 2 ≤ (∫ x, R x ∂μ) * (∫ x, B x ∂μ) := by
  let b := ∫ x, B x ∂μ
  let t := ‖∫ x, T x ∂μ‖
  have hb' : 0 ≤ b := integral_nonneg_of_ae hb
  rcases hb'.eq_or_lt with hz | hp
  · have h0 := (integral_eq_zero_iff_of_nonneg_ae hb hB).mp hz.symm
    have he : T =ᵐ[μ] 0 := by
      filter_upwards [h, h0] with x hx hx'
      change B x = 0 at hx'
      rw [hx', mul_zero] at hx
      exact norm_eq_zero.mp (by nlinarith only [hx])
    rw [integral_congr_ae he]
    simp only [Pi.zero_apply, integral_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (integral_nonneg_of_ae hr) hb'
  have ht : 0 ≤ t := norm_nonneg _
  have hc : 0 ≤ 2 * b * t := mul_nonneg (mul_nonneg zero_le_two hp.le) ht
  have hi : ‖∫ x, (2 * b * t) • T x ∂μ‖ ≤ ∫ x, b ^ 2 * R x + t ^ 2 * B x ∂μ := by
    refine norm_integral_le_of_norm_le ((hR.const_mul _).add (hB.const_mul _)) ?_
    filter_upwards [h, hr, hb] with x hx hrx hbx
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg (sq_nonneg _) hrx)
      (mul_nonneg (sq_nonneg _) hbx))
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (2 * b * t)),
      sq_nonneg (b ^ 2 * R x - t ^ 2 * B x)]
  rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    integral_add (hR.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul] at hi
  change 2 * b * t * t ≤ b ^ 2 * (∫ x, R x ∂μ) + t ^ 2 * b at hi
  change t ^ 2 ≤ (∫ x, R x ∂μ) * b
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hi]

end LeanGeometry.Kahler
