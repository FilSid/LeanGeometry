module

public import LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.DyadicSurfaceQuotients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform summation of dyadic smoothing estimates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

variable {F : Type*} [NormedAddCommGroup F]
    {k : ℕ} {a r R C t : ℝ} {P : ℝ → F}

private theorem scale_shift (k : ℕ) (a r : ℝ) (ht : 0 < t) :
    (r/(2*t))^k * (2*t)^a = ((1/2:ℝ)^((k:ℝ)-a)) * ((r/t)^k * t^a) := by
  rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_sub (by norm_num),Real.rpow_natCast,
    Real.mul_rpow (by norm_num) ht.le,show r/(2*t)=2⁻¹*(r/t) by ring,mul_pow,inv_pow]
  rw [inv_div,div_eq_mul_inv]
  ring

private theorem coarse_scales (ha : a < (k:ℝ)) (hr : 0 < r) (hC : 0 < C)
    (h0 : ∀ t ∈ Icc (R/2) R, ‖P t‖ ≤ C * ((r/t)^k * t^a))
    (h1 : ∀ t ∈ Icc r R, ‖P t - P (t/2)‖ ≤ C * ((r/t)^k * t^a))
    (ht : t ∈ Icc r R) :
    ‖P t‖ ≤ C / (1-(1/2:ℝ)^((k:ℝ)-a)) * ((r/t)^k * t^a) := by
  let q := (1/2:ℝ)^((k:ℝ)-a)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hqp : 0 < q := by unfold q; positivity
  have ht0 := hr.trans_le ht.1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/t) (show (1:ℝ) < 2 by norm_num)
  have hb := (div_lt_iff₀ ht0).mp hn
  clear hn
  induction n generalizing t with
  | zero => rw [pow_zero,one_mul] at hb; exact False.elim (hb.not_ge ht.2)
  | succ n ih =>
    by_cases hu : R/2 ≤ t
    · refine (h0 _ ⟨hu,ht.2⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (le_div_iff₀ (sub_pos.mpr hq)).mpr (by nlinarith)
    have ht' : 2*t ∈ Icc r R := ⟨by linarith [ht.1],by linarith⟩
    have h := ih ht' (by positivity) (by rw [pow_succ,mul_assoc] at hb; exact hb)
    have hu' := h1 _ ht'
    rw [mul_div_cancel_left₀ _ (by norm_num),norm_sub_rev] at hu'
    rw [scale_shift _ _ _ ht0] at h hu'
    refine (norm_le_norm_sub_add _ (P (2*t))).trans ((add_le_add hu' h).trans ?_)
    let m := (r/t)^k * t^a
    have hm : 0 ≤ m := by unfold m; positivity
    change C*(q*m) + C/(1-q)*(q*m) ≤ C/(1-q)*m
    calc
      _ ≤ C*m + C/(1-q)*(q*m) := by gcongr; exact mul_le_of_le_one_left hm hq.le
      _ = _ := by field_simp; ring

private theorem all_scales (ha : a < (k:ℝ)) (hr : r ∈ Ioc (0:ℝ) R) (hC : 0 < C)
    (h0 : ∀ t ∈ Icc (R/2) R, ‖P t‖ ≤ C * ((r/t)^k * t^a))
    (h1 : ∀ t ∈ Icc r R, ‖P t - P (t/2)‖ ≤ C * ((r/t)^k * t^a))
    (h2 : ∀ t ∈ Ioc (0:ℝ) r, ‖P t - P (t/2)‖ ≤ C * t * r^(a-1))
    {b : F} (hb : Tendsto P (𝓝[>] 0) (𝓝 b)) :
    ‖b‖ ≤ (2*C + C / (1-(1/2:ℝ)^((k:ℝ)-a))) * r^a := by
  have hc := coarse_scales ha hr.1 hC h0 h1 (show r ∈ Icc r R from ⟨le_rfl,hr.2⟩)
  rw [div_self hr.1.ne',one_pow,one_mul] at hc
  have ht : Tendsto (fun n ↦ step n*r) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using step_limit.mul_const r,Eventually.of_forall fun n ↦ mul_pos (step_pos n) hr.1⟩
  have he (n : ℕ) : dist (P (step n*r)) (P (step (n+1)*r)) ≤
      C*r^a*(1/2:ℝ)^n := by
    rw [dist_eq_norm,step_succ,div_mul_eq_mul_div]
    refine (h2 _ ⟨mul_pos (step_pos n) hr.1,mul_le_of_le_one_left hr.1.le (step_le n)⟩).trans_eq ?_
    rw [Real.rpow_sub hr.1,Real.rpow_one]
    have := hr.1
    unfold step
    field_simp
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) he (hb.comp ht)
  rw [dist_eq_norm,step,pow_zero,one_mul,norm_sub_rev] at h
  exact (norm_le_norm_sub_add b (P r)).trans ((add_le_add h hc).trans_eq (by ring))

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
