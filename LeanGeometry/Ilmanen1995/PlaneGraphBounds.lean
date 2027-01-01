module

public import LeanGeometry.Ilmanen1995.PlaneGraphHessian
import all LeanGeometry.Ilmanen1995.PrescribedGraphBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Continuing a two-dimensional tangent graph in arbitrary codimension

Use the two components of the barrier to stay inside the curvature window
and keep the differential close to the fixed horizontal inclusion.
-/

namespace LeanGeometry.Ilmanen1995

open Metric Set
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform bounds up to every intermediate radius of a tangent graph at
a point where the normal curvature doubles at most once in the window. -/
public theorem plane_graph_bounds_3L {L k R : ℝ} {e : Fin 2 → E} {F : P → E} {z : P}
    (hL : 0 < L) (hk : 0 < k) (hcap : L * k ≤ 1/256) (hR : R ≤ 3 * L)
    (hF : IsPlaneShrinkerGraphOn e F (ball z R)) (hz : D F z = planeLift e)
    (hbound : ∀ y ∈ ball z R, dist (F y) (F z) < 8 * L → chartMaxNormalCurvature F y ≤ 2 * k) :
    ∀ y ∈ ball z R, ‖D F y - planeLift e‖ ≤ quantitativeCGrad ∧
      dist (F y) (F z) ≤ 6 * L ∧ ‖D (D F) y‖ ≤ 8 * k := by
  intro w hw
  let ρ := dist w z
  have hρ : ρ < R := mem_ball.mp hw
  let f := fun y ↦ max (12 * L * ‖D F y - planeLift e‖) (dist (F y) (F z))
  have hd := hF.2.1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hf : ContinuousOn f (closedBall z ρ) := by
    simp only [f, dist_eq_norm]
    exact ((continuousOn_const.mul (hd.sub continuousOn_const).norm).sup
      (hF.2.1.continuousOn.sub continuousOn_const).norm).mono (closedBall_subset_ball hρ)
  have hz' : f z < 6 * L := by simp [f, hz]; positivity
  have hg (y : P) (hy : y ∈ ball z R) (h : f y < 6 * L) :
      ‖D F y - planeLift e‖ ≤ quantitativeCGrad ∧
        dist (F y) (F z) ≤ 6 * L ∧ ‖D (D F) y‖ ≤ 8 * k := by
    obtain ⟨h1, h2⟩ := max_lt_iff.mp h
    have hs : ‖D F y - planeLift e‖ ≤ quantitativeCGrad := by
      apply le_of_mul_le_mul_left _ (show 0 < 12 * L by positivity)
      unfold quantitativeCGrad
      linarith
    refine ⟨hs, h2.le, ?_⟩
    have hc := hbound y hy (h2.trans (by linarith))
    linarith only [hc, hF.hessian_le isOpen_ball hy hs]
  refine hg w hw (ball_barrier hf hz' (by linarith : 2 * ρ < 6 * L) ?_ w
    (mem_closedBall.mpr le_rfl))
  intro r hr hrρ hpre y hy
  have hb := ball_subset_ball (x := z) (hrρ.trans hρ.le)
  have hs (x) (hx : x ∈ ball z r) := hF.2.1.contDiffAt (isOpen_ball.mem_nhds (hb hx))
  have hlin : ∀ x ∈ ball z r, ‖D F x‖ ≤ 2 := by
    intro x hx
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
    intro u hu
    have hd := (D F x - planeLift e).le_opNorm u
    rw [sub_apply, hu, mul_one] at hd
    have hv : ‖D F x u - planeLift e u‖ ≤ 1/2 := hd.trans (hg x (hb hx) (hpre x hx)).1
    have hl := norm_planeLift_le_three_halves hF.1 u
    rw [hu] at hl
    linarith [norm_le_norm_sub_add (D F x u) (planeLift e u)]
  have hm := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hs x hx).differentiableAt (by simp)) hlin (mem_ball_self hr) hy
  have hm' := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ ((hs x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    (fun x hx ↦ (hg x (hb hx) (hpre x hx)).2.2) (mem_ball_self hr) hy
  rw [hz] at hm'
  have hdist : ‖y - z‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hy).le.trans hrρ
  apply max_le
  · have hgrad := hm'.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hgrad hL.le,
      mul_le_mul_of_nonneg_right hcap (hr.le.trans hrρ), hr, hrρ]
  · rw [dist_eq_norm]
    exact hm.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))

end LeanGeometry.Ilmanen1995
