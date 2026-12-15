module

import all LeanGeometry.Ilmanen1995.HeightRadialDerivative
import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.PlanarStationaryMarks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Canceling the tangential derivative in a radial height test -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SurfaceHeight

private noncomputable def test (u : E → ℝ) (v y : E) (r : ℝ) (x : E) : E :=
  (surfaceHeightCutoff y r x * u x) • (x-y) + (r^2 * primitive (‖x-y‖^2/r^2)) • v

omit [FiniteDimensional ℝ E] in
private theorem test_smooth {u : E → ℝ} (hu : ContDiff ℝ 1 u) (v y : E) (r : ℝ) :
    ContDiff ℝ 1 (test u v y r) :=
  (((cutoff_smooth y r).mul hu).smul (contDiff_id.sub contDiff_const)).add
    ((contDiff_const.mul (smooth_primitive.comp (contDiff_ratio y r))).smul contDiff_const)

omit [FiniteDimensional ℝ E] in
private theorem test_zero (u : E → ℝ) (v : E) {y x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∉ Metric.ball y r) : test u v y r x = 0 := by
  simp [test,cutoff_zero hr hx,primitive_zero (ratio_ge_one hr hx)]

private theorem test_compact (u : E → ℝ) (v y : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (test u v y r) :=
  (isCompact_closedBall y r).of_isClosed_subset isClosed_closure <|
    closure_minimal (fun _ hx ↦ Metric.ball_subset_closedBall
      (by_contra fun h ↦ hx (test_zero u v hr h))) Metric.isClosed_closedBall

private theorem divergence_add {X Y : E → E}
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y) (q : SurfaceVarifoldPoint E) :
    surfaceVarifoldDivergence (fun z ↦ X z + Y z) q =
      surfaceVarifoldDivergence X q + surfaceVarifoldDivergence Y q := by
  simp only [surfaceVarifoldDivergence,
    fderiv_fun_add (hX.differentiable_one _) (hY.differentiable_one _),
    ContinuousLinearMap.toLinearMap_add,LinearMap.add_comp,map_add]

private theorem test_divergence
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    (y : E) {r : ℝ} (hr : 0 < r) (q : SurfaceVarifoldPoint E) :
    surfaceVarifoldDivergence (test u v y r) q =
      2 * (surfaceHeightCutoff y r q.1 * u q.1) +
      u q.1 * (deriv profile (‖q.1-y‖^2/r^2) * (2/r^2)) *
        ⟪q.1-y,q.2.val (q.1-y)⟫_ℝ := by
  let Q (x : E) := ‖x-y‖^2/r^2
  let f (x : E) := surfaceHeightCutoff y r x * u x
  let g (x : E) := r^2 * primitive (Q x)
  have hf : ContDiff ℝ 1 f := (cutoff_smooth y r).mul hu
  have hg : ContDiff ℝ 1 g := contDiff_const.mul (smooth_primitive.comp (contDiff_ratio y r))
  have hdf := ((smooth_profile.differentiable_one (Q q.1)).hasDerivAt.comp_hasFDerivAt
    q.1 (fd_ratio y q.1 r)).mul (hu.differentiable_one q.1).hasFDerivAt
  have hdg := ((primitive_deriv (Q q.1)).comp_hasFDerivAt q.1 (fd_ratio y q.1 r)).const_mul (r^2)
  have hdv : surfaceVarifoldDivergence (fun _ ↦ v) q = 0 := by
    simp [surfaceVarifoldDivergence]
  change surfaceVarifoldDivergence (fun z ↦ (f z • (z-y)) + g z • v) q = _
  rw [divergence_add (X := fun z ↦ f z • (z-y)) (Y := fun z ↦ g z • v)
      (hf.smul (contDiff_id.sub contDiff_const)) (hg.smul contDiff_const),
    surfaceVarifoldDivergence_smul_displacement hf.differentiable_one,
    divergence_smul_test (Y := fun _ ↦ v) hg contDiff_const,hdv]
  rw [show fderiv ℝ f q.1 = _ from hdf.fderiv,show fderiv ℝ g q.1 = _ from hdg.fderiv]
  have he : ⟪q.1-y,q.2.val v⟫_ℝ = ⟪v,q.2.val (q.1-y)⟫_ℝ := by
    obtain ⟨L,_,hL⟩ := q.2.property
    rw [← hL,← L.inner_starProjection_left_eq_right,real_inner_comm]
  simp only [add_apply,_root_.smul_apply,smul_eq_mul,hdu,
    innerSL_apply_apply,he,mul_zero,zero_add,comp_apply,f,Q]
  change 2 * (profile _ * u q.1) + _ + _ = 2 * (profile _ * u q.1) + _
  field_simp
  ring

private theorem le_test_divergence
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    (y : E) {r : ℝ} (hr : 0 < r) (q : SurfaceVarifoldPoint E)
    (ha : q.1 ∈ Metric.ball y r → 0 ≤ u q.1) :
    2 * (surfaceHeightCutoff y r q.1 * u q.1) -
      r * (cutoffDeriv y r q.1 * u q.1) ≤ surfaceVarifoldDivergence (test u v y r) q := by
  rw [test_divergence hu hdu y hr]
  let t := ‖q.1-y‖^2/r^2
  have hn : u q.1 * (deriv profile t * (2/r^2)) ≤ 0 := by
    rw [(profile_deriv t).deriv]
    by_cases h : q.1 ∈ Metric.ball y r
    · exact mul_nonpos_of_nonneg_of_nonpos (ha h)
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_left ..)) (by positivity))
    · simp [max_eq_left (sub_nonpos.mpr (show 1 ≤ t from ratio_ge_one hr h))]
  have hp : ‖q.2.val (q.1-y)‖ ≤ ‖q.1-y‖ := by
    obtain ⟨L,_,hL⟩ := q.2.property
    rw [← hL]
    exact L.norm_starProjection_apply_le _
  have hi : ⟪q.1-y,q.2.val (q.1-y)⟫_ℝ ≤ ‖q.1-y‖^2 :=
    (real_inner_le_norm _ _).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonpos_left hi hn))
  unfold cutoffDeriv
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem test_bound {u : E → ℝ} (v : E) {y x : E} {r A : ℝ}
    (hx : x ∈ Metric.ball y r) (ha : u x ∈ Icc 0 A) :
    ‖test u v y r x‖ ≤ r * (A + r * ‖v‖) := by
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have hr := (norm_nonneg _).trans hx.le
  obtain ⟨hp,hp'⟩ := cutoff_bound y x r
  obtain ⟨hg,hg'⟩ := primitive_bounds (div_nonneg (sq_nonneg ‖x-y‖) (sq_nonneg r))
  have h1 : ‖(surfaceHeightCutoff y r x * u x) • (x-y)‖ ≤ A*r := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hp ha.1)]
    exact mul_le_mul ((mul_le_of_le_one_left ha.1 hp').trans ha.2)
      hx.le (norm_nonneg _) (ha.1.trans ha.2)
  have h2 : ‖(r^2 * primitive (‖x-y‖^2/r^2)) • v‖ ≤ r^2*‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hg') (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end SurfaceHeight

end LeanGeometry.Ilmanen1995
