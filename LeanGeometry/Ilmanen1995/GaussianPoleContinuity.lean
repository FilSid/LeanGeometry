module

public import LeanGeometry.Ilmanen1995.GaussianVagueLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Domination of translated and changing Gaussian kernels -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem shifted_gaussian_le {s t q : ℝ} (ht : t < s)
    (hl : (s-t)/2 < q-t) (hu : q-t < 2*(s-t)) (x y z : E) (hz : ‖z-y‖ < 1) :
    backwardGaussian 2 q (x-z) t ≤
      (8 * Real.exp (1/(8*(s-t)))) * backwardGaussian 2 (t+4*(s-t)) (x-y) t := by
  have hd := sub_pos.mpr ht
  have hp := (half_pos hd).trans hl
  have hsq : ‖x-y‖^2 ≤ 2 * ‖x-z‖^2 + 2 := by
    have h : ‖x-y‖ ≤ ‖x-z‖+1 :=
      (norm_sub_le_norm_sub_add_norm_sub x z y).trans (add_le_add le_rfl hz.le)
    nlinarith [sq_nonneg (‖x-z‖-1),norm_nonneg (x-y)]
  have h₁ : (4*Real.pi*(q-t))⁻¹ ≤ 8 * (4*Real.pi*(4*(s-t)))⁻¹ := by
    calc
      _ ≤ (4*Real.pi*((s-t)/2))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_left hl.le (by positivity))
      _ = _ := by field_simp; norm_num
  have h₂ : -‖x-z‖^2/(4*(q-t)) ≤ 1/(8*(s-t)) + -‖x-y‖^2/(4*(4*(s-t))) := by
    calc
      _ ≤ -‖x-z‖^2/(4*(2*(s-t))) := by
        rw [neg_div,neg_div,neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hu.le (by norm_num))
      _ ≤ _ := by
        field_simp
        linarith
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  simp only [backwardGaussian,hdim,Real.rpow_neg_one,add_sub_cancel_left]
  have he := Real.exp_le_exp.mpr h₂
  rw [Real.exp_add] at he
  exact (mul_le_mul h₁ he (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

/-- Continuity in the pole at a fixed observation time. A single
broader Gaussian at the limiting center suffices for domination. -/
public theorem tendsto_surfaceGaussianMass_pole
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : Measure E} {y : E} {s t : ℝ} (ht : t < s)
    (hI : Integrable (fun x ↦ backwardGaussian 2 (t+4*(s-t)) (x-y) t) μ)
    {z : ι → E} {q : ι → ℝ} (hz : Tendsto z l (𝓝 y)) (hq : Tendsto q l (𝓝 s)) :
    Tendsto (fun j ↦ surfaceGaussianMass μ (z j) (q j) t) l
      (𝓝 (surfaceGaussianMass μ y s t)) := by
  have hd := sub_pos.mpr ht
  apply tendsto_integral_filter_of_dominated_convergence _
    _ _ (hI.const_mul (8 * Real.exp (1/(8*(s-t)))))
  · refine .of_forall fun x ↦ ?_
    have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
    simp only [backwardGaussian,hdim,Real.rpow_neg_one]
    exact (((hq.sub_const t).const_mul _).inv₀ (by positivity)).mul
      (((((hz.const_sub x).norm.pow 2).neg).div ((hq.sub_const t).const_mul _)
        (by positivity)).rexp)
  · refine .of_forall fun j ↦ Continuous.aestronglyMeasurable ?_
    unfold backwardGaussian
    fun_prop
  · filter_upwards [(hq.sub_const t).eventually (Ioo_mem_nhds (half_lt_self hd)
      (by linarith : s-t < 2*(s-t))),hz.eventually (Metric.ball_mem_nhds y zero_lt_one)] with j hj hj'
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (backwardGaussian_pos _ (show t < q j by linarith [hj.1]) _).le]
    exact shifted_gaussian_le ht hj.1 hj.2 _ _ _ (by rwa [← dist_eq_norm])

end LeanGeometry.Ilmanen1995
