module

import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # First-order expansion of the cutoff in its center -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SurfaceHeight

private theorem profile_remainder (a b : ℝ) :
    |profile b - profile a + 2*max 0 (1-a)*(b-a)| ≤ (b-a)^2 := by
  unfold profile
  rcases le_total a 1 with ha | ha
  · rw [max_eq_right (sub_nonneg.mpr ha)]
    rcases le_total b 1 with hb | hb
    · rw [max_eq_right (sub_nonneg.mpr hb)]
      rw [show (1-b)^2-(1-a)^2+2*(1-a)*(b-a) = (b-a)^2 from by ring,abs_of_nonneg (sq_nonneg _)]
    rw [max_eq_left (sub_nonpos.mpr hb)]
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      sq_nonneg (1-a),sq_nonneg (1-b)]
  rw [max_eq_left (sub_nonpos.mpr ha),sq (0:ℝ),mul_zero,mul_zero,zero_mul,add_zero,sub_zero,
    abs_of_nonneg (sq_nonneg _)]
  rcases le_total b 1 with hb | hb
  swap
  · rw [max_eq_left (sub_nonpos.mpr hb),sq (0:ℝ),mul_zero]
    exact sq_nonneg _
  rw [← neg_sq (b-a),(show -(b-a) = a-b from neg_sub ..)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by linarith) (by linarith)) _

omit [InnerProductSpace ℝ E] in
private theorem ratio_diff {x y z : E} {r : ℝ} (hr : 0 < r)
    (hx : ‖x-y‖ ≤ 2*r) (hz : ‖z-y‖ ≤ r) :
    |‖x-z‖^2/r^2 - ‖x-y‖^2/r^2| ≤ 5*‖z-y‖/r := by
  have hh : |‖x-z‖-‖x-y‖| ≤ ‖z-y‖ := by
    apply (abs_norm_sub_norm_le (x-z) (x-y)).trans
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  have hb : ‖x-z‖ + ‖x-y‖ ≤ 5*r := by
    linarith [(abs_le.mp hh).2]
  rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hr),sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul hb hh (abs_nonneg _) (by positivity)) (sq_nonneg r)).trans_eq (by field_simp)

private noncomputable def slope (y : E) (r : ℝ) (x : E) :=
  (4 * max 0 (1 - ‖x-y‖^2/r^2) / r^2) • (x-y)

private theorem slope_zero {x y : E} {r : ℝ} (hr : 0 < r) (hx : x ∉ Metric.ball y r) :
    slope y r x = 0 := by
  simp [slope,max_eq_left (sub_nonpos.mpr (ratio_ge_one hr hx))]

private theorem slope_bound (x y : E) {r : ℝ} (hr : 0 < r) : ‖slope y r x‖ ≤ 4/r := by
  by_cases h : x ∈ Metric.ball y r
  · rw [Metric.mem_ball,dist_eq_norm] at h
    rw [slope,norm_smul,Real.norm_of_nonneg (by positivity)]
    have he : max 0 (1 - ‖x-y‖^2/r^2) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (by positivity))
    calc
      _ ≤ 4 * 1 / r^2 * r := by gcongr
      _ = _ := by field_simp
  rw [slope_zero hr h,norm_zero]
  positivity

private theorem cutoff_remainder {x y z : E} {r : ℝ} (hr : 0 < r)
    (hx : ‖x-y‖ ≤ 2*r) (hz : ‖z-y‖ ≤ r) :
    |surfaceHeightCutoff z r x - surfaceHeightCutoff y r x - ⟪slope y r x,z-y⟫_ℝ| ≤
      27*(‖z-y‖/r)^2 := by
  let a := ‖x-y‖^2/r^2
  let b := ‖x-z‖^2/r^2
  let m := max 0 (1-a)
  have hm : m ≤ 1 := max_le zero_le_one (sub_le_self _ (by unfold a; positivity))
  have hm' : 0 ≤ m := le_max_left ..
  have he : (b-a)*r^2 = ‖z-y‖^2 - 2*⟪x-y,z-y⟫_ℝ := by
    unfold a b
    rw [← sub_div,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    have hh := norm_sub_sq_real (x-y) (z-y)
    rw [sub_sub_sub_cancel_right] at hh
    linarith
  have hs : -⟪slope y r x,z-y⟫_ℝ = 2*m*(b-a) - 2*m*(‖z-y‖/r)^2 := by
    rw [slope,real_inner_smul_left]
    change -(4*m/r^2 * _) = _
    field_simp
    linarith only [congrArg (fun t ↦ 2*m*t) he]
  have hd : (b-a)^2 ≤ 25*(‖z-y‖/r)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (ratio_diff hr hx hz) 2
    rw [sq_abs] at hh
    exact hh.trans_eq (by ring)
  rw [sub_eq_add_neg _ (inner ℝ _ _),hs,← add_sub_assoc]
  change |profile b - profile a + 2*m*(b-a) - 2*m*(‖z-y‖/r)^2| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*m*(‖z-y‖/r)^2)]
  have hh : |profile b - profile a + 2*m*(b-a)| ≤ (b-a)^2 := profile_remainder a b
  linarith only [hd,hh,mul_le_mul_of_nonneg_right hm (sq_nonneg (‖z-y‖/r))]

private theorem slope_cont (y : E) (r : ℝ) : Continuous (slope y r) := by
  unfold slope
  fun_prop

variable [FiniteDimensional ℝ E]

private theorem slope_compact (y : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (slope y r) :=
  (isCompact_closedBall y r).of_isClosed_subset isClosed_closure <|
    closure_minimal (fun _ hx ↦ Metric.ball_subset_closedBall
      (by_contra fun h ↦ hx (slope_zero hr h))) Metric.isClosed_closedBall

end SurfaceHeight

end LeanGeometry.Ilmanen1995
