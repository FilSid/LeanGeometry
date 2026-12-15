module

public import LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.LocalGaussianCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic positive-part radial weight for height estimates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For positive radius, a radial weight on the disk. On every two-plane
through its center the integral is one third of the disk area. -/
@[expose] public noncomputable def surfaceHeightCutoff (y : E) (r : ℝ) (x : E) : ℝ :=
  (max 0 (1 - ‖x-y‖^2/r^2))^2

namespace SurfaceHeight

private noncomputable def profile (t : ℝ) : ℝ := (max 0 (1-t))^2

private noncomputable def primitive (t : ℝ) : ℝ := (max 0 (1-t))^3/6

private theorem smooth_profile : ContDiff ℝ 1 profile :=
  (contDiff_posPart_pow (n := 2) (by decide)).comp (contDiff_const.sub contDiff_id)

private theorem smooth_primitive : ContDiff ℝ 1 primitive :=
  ((contDiff_posPart_pow (n := 3) (by decide)).comp (contDiff_const.sub contDiff_id)).div_const _

private theorem profile_deriv (t : ℝ) :
    HasDerivAt profile (-2 * max 0 (1-t)) t := by
  refine ((hasDerivAt_posPart_pow (n := 2) (by decide) (1-t)).comp t
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))).congr_deriv ?_
  norm_num

private theorem primitive_deriv (t : ℝ) :
    HasDerivAt primitive (-profile t/2) t := by
  refine (((hasDerivAt_posPart_pow (n := 3) (by decide) (1-t)).comp t
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))).div_const 6).congr_deriv ?_
  norm_num [profile]
  ring

private theorem profile_zero {t : ℝ} (ht : 1 ≤ t) : profile t = 0 := by
  simp [profile,max_eq_left (sub_nonpos.mpr ht)]

private theorem primitive_zero {t : ℝ} (ht : 1 ≤ t) : primitive t = 0 := by
  simp [primitive,max_eq_left (sub_nonpos.mpr ht)]

private theorem profile_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profile t ∧ profile t ≤ 1 := by
  exact ⟨sq_nonneg _,pow_le_one₀ (le_max_left 0 _) (max_le zero_le_one (sub_le_self _ ht))⟩

private theorem primitive_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ primitive t ∧ primitive t ≤ 1 := by
  have h := pow_le_one₀ (le_max_left 0 _) (max_le zero_le_one (sub_le_self 1 ht)) (n := 3)
  unfold primitive
  constructor
  · positivity
  · linarith

private theorem contDiff_ratio (y : E) (r : ℝ) :
    ContDiff ℝ 1 (fun x ↦ ‖x-y‖^2/r^2) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _

private theorem fd_ratio (y x : E) (r : ℝ) :
    HasFDerivAt (fun z ↦ ‖z-y‖^2/r^2) ((2/r^2) • innerSL ℝ (x-y)) x := by
  have hd := (((hasFDerivAt_id x).sub_const y).norm_sq).const_smul ((r^2)⁻¹)
  convert hd using 1
  · funext z
    simp only [id_eq, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · ext z
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      _root_.smul_apply,smul_eq_mul,id_eq,div_eq_mul_inv]
    ring

private theorem cutoff_smooth (y : E) (r : ℝ) : ContDiff ℝ 1 (surfaceHeightCutoff y r) :=
  smooth_profile.comp (contDiff_ratio y r)

omit [InnerProductSpace ℝ E] in
private theorem ratio_ge_one {y x : E} {r : ℝ} (hr : 0 < r) (hx : x ∉ Metric.ball y r) :
    1 ≤ ‖x-y‖^2/r^2 := by
  rw [Metric.mem_ball, dist_eq_norm,not_lt] at hx
  exact (one_le_div (by positivity)).mpr (sq_le_sq₀ hr.le (norm_nonneg _) |>.mpr hx)

omit [InnerProductSpace ℝ E] in
private theorem cutoff_zero {y x : E} {r : ℝ} (hr : 0 < r) (hx : x ∉ Metric.ball y r) :
    surfaceHeightCutoff y r x = 0 := profile_zero (ratio_ge_one hr hx)

omit [InnerProductSpace ℝ E] in
private theorem cutoff_bound (y x : E) (r : ℝ) :
    0 ≤ surfaceHeightCutoff y r x ∧ surfaceHeightCutoff y r x ≤ 1 :=
  profile_bounds (div_nonneg (sq_nonneg _) (sq_nonneg _))

variable [FiniteDimensional ℝ E]

private theorem cutoff_compact (y : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (surfaceHeightCutoff y r) :=
  (isCompact_closedBall y r).of_isClosed_subset isClosed_closure <|
    closure_minimal (fun _ hx ↦ Metric.ball_subset_closedBall
      (by_contra fun h ↦ hx (cutoff_zero hr h))) Metric.isClosed_closedBall

variable [MeasurableSpace E] [BorelSpace E]

private theorem cutoff_integ (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (y : E) {r : ℝ} (hr : 0 < r) :
    Integrable (surfaceHeightCutoff y r) μ :=
  (cutoff_smooth y r).continuous.integrable_of_hasCompactSupport (cutoff_compact y hr)

private theorem cutoff_integ_mul (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : Continuous u) (y : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ surfaceHeightCutoff y r x * u x) μ :=
  ((cutoff_smooth y r).continuous.mul hu).integrable_of_hasCompactSupport
    (cutoff_compact y hr).mul_right

end SurfaceHeight

end LeanGeometry.Ilmanen1995
