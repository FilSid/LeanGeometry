module

import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.HeightCutoffTaylor
import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Linear approximation of the weighted average -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
variable {c δ H r : ℝ} {y : E}

private noncomputable def tilt (μ : Measure E) (c : ℝ) (y : E) (r : ℝ) (u : E → ℝ) : E :=
  (1/c) • ((1/r^2) • (∫ x, u x • slope y r x ∂μ))

private theorem integrable_slope (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : Continuous u) (y : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ u x • slope y r x) μ :=
  (hu.smul (slope_cont y r)).integrable_of_hasCompactSupport (slope_compact y hr).smul_left

private theorem Disk.norm_tilt_le (b : Disk W c δ H y r)
    {u : E → ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → |u x| ≤ B) :
    ‖tilt (surfaceVarifoldMass W) c y r u‖ ≤ 16*B/r := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hc := b.coeff
  have hr := b.radius
  have ho (x : E) (hx : x ∉ Metric.ball y r) : u x • slope y r x = 0 := by
    rw [slope_zero hr hx,smul_zero]
  have hb : ‖∫ x, u x • slope y r x ∂μ‖ ≤ μ.real (Metric.ball y r) * (B*(4/r)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho,mul_comm (μ.real _)]
    apply norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with x hx hx'
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (ha x hx' hx) (slope_bound x y hr) (norm_nonneg _) hB
  rw [tilt,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hμ : μ.real (Metric.ball y r) ≤ 4*c*r^2 :=
    (b.upper _ ⟨hr,le_rfl⟩).trans (by have hh := b.slack.2; gcongr; linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right hμ (by positivity))) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by field_simp; ring)

private theorem average_remainder_eq (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : Continuous u) (c : ℝ) (y z : E) {r : ℝ} (hr : 0 < r) :
    average μ c z r u - average μ c y r u - ⟪tilt μ c y r u,z-y⟫_ℝ =
    (∫ x, (surfaceHeightCutoff z r x - surfaceHeightCutoff y r x -
      ⟪slope y r x,z-y⟫_ℝ) * u x ∂μ) / r^2 / c := by
  let L := innerSL ℝ (z-y)
  have hi := cutoff_integ_mul μ hu z hr
  have hj := cutoff_integ_mul μ hu y hr
  have hk := integrable_slope μ hu y hr
  have he (x : E) : ⟪slope y r x,z-y⟫_ℝ * u x = L (u x • slope y r x) := by
    rw [real_inner_comm]
    unfold L
    rw [innerSL_apply_apply,real_inner_smul_right,mul_comm]
  simp_rw [sub_mul,he]
  rw [integral_sub (f := fun x ↦ surfaceHeightCutoff z r x * u x - surfaceHeightCutoff y r x * u x)
    (hi.sub hj) (L.integrable_comp hk),integral_sub hi hj,
    L.integral_comp_comm hk,tilt,real_inner_smul_left,real_inner_smul_left,real_inner_comm]
  unfold average L
  rw [innerSL_apply_apply]
  ring

private theorem Disk.average_remainder (b : Disk W c δ H y (2*r))
    {u : E → ℝ} (hu : Continuous u)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y (2*r) → |u x| ≤ B)
    {z : E} (hz : ‖z-y‖ ≤ r) :
    |average (surfaceVarifoldMass W) c z r u - average (surfaceVarifoldMass W) c y r u -
      ⟪tilt (surfaceVarifoldMass W) c y r u,z-y⟫_ℝ| ≤ 432*B*(‖z-y‖/r)^2 := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hr : 0 < r := by linarith [b.radius]
  have hc := b.coeff
  let f (x : E) := (surfaceHeightCutoff z r x - surfaceHeightCutoff y r x -
    ⟪slope y r x,z-y⟫_ℝ) * u x
  have ho (x : E) (hx : x ∉ Metric.ball y (2*r)) : f x = 0 := by
    have h1 : x ∉ Metric.ball y r := mt (@Metric.ball_subset_ball E _ y r (2*r)
      (by linarith) x) hx
    have h2 : x ∉ Metric.ball z r := by
      rw [Metric.mem_ball,dist_eq_norm,not_lt] at hx ⊢
      linarith [norm_sub_le_norm_sub_add_norm_sub x z y]
    simp [f,cutoff_zero hr h1,cutoff_zero hr h2,slope_zero hr h1]
  have hb : ‖∫ x, f x ∂μ‖ ≤ 27*(‖z-y‖/r)^2 * B * μ.real (Metric.ball y (2*r)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
    apply norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with x hx hx'
    have hx'' : ‖x-y‖ ≤ 2*r := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le
    rw [Real.norm_eq_abs,show f x = _ from rfl,abs_mul]
    exact mul_le_mul (cutoff_remainder hr hx'' hz) (ha x hx' hx) (abs_nonneg _) (by positivity)
  have hμ : μ.real (Metric.ball y (2*r)) ≤ 4*c*(2*r)^2 :=
    (b.upper _ ⟨b.radius,le_rfl⟩).trans (by have hh := b.slack.2; gcongr; linarith)
  rw [average_remainder_eq _ hu _ _ _ hr,abs_div,abs_div,abs_of_pos (sq_pos_of_pos hr),
    abs_of_pos hc,div_le_iff₀ hc,div_le_iff₀ (sq_pos_of_pos hr),← Real.norm_eq_abs]
  exact hb.trans ((mul_le_mul_of_nonneg_left hμ (by positivity)).trans_eq (by ring))

end SurfaceHeight

end LeanGeometry.Ilmanen1995
