module

public import LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import all LeanGeometry.Ilmanen1995.PrescribedGraphBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A priori estimates on every intermediate horizontal graph

The first exit argument applies before reaching the target parameter radius,
even if the current open domain has no regular boundary extension.
-/

namespace LeanGeometry.Ilmanen1995
open Metric Set
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A horizontal graph remains strictly within the curvature-control window
and the small-slope range up to the full prescribed parameter radius. -/
public theorem graph_bounds_3L (e : OrthonormalBasis (Fin 3) ℝ E) {u : P → ℝ} {z : P}
    {R L k : ℝ} (hL : 0 < L) (hk : 0 < k) (hcap : L * k ≤ 1/256) (hR : R ≤ 3 * L)
    (hu : ContDiffOn ℝ 2 u (ball z R)) (hz : D u z = 0)
    (hcurv : ∀ y ∈ ball z R, dist (frameGraphParam e u y) (frameGraphParam e u z) < 8 * L →
      chartMaxNormalCurvature (frameGraphParam e u) y ≤ 2 * k) :
    ∀ y ∈ ball z R, ‖D u y‖ ≤ quantitativeCGrad ∧
      dist (frameGraphParam e u y) (frameGraphParam e u z) ≤ 6 * L := by
  intro w hw
  let ρ := dist w z
  have hρ : ρ < R := mem_ball.mp hw
  let F := frameGraphParam e u
  let f := fun y ↦ max (12 * L * ‖D u y‖) (dist (F y) (F z))
  have hd := hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hF := (contDiffOn_frameGraphParam e hu).continuousOn
  have hf : ContinuousOn f (closedBall z ρ) := by
    simp only [f, F, dist_eq_norm]
    exact ((continuousOn_const.mul hd.norm).sup (hF.sub continuousOn_const).norm).mono
      (closedBall_subset_ball hρ)
  have hz' : f z < 6 * L := by simp [f, hz]; positivity
  have hg (y : P) (h : f y < 6 * L) :
      ‖D u y‖ ≤ quantitativeCGrad ∧ dist (F y) (F z) ≤ 6 * L := by
    obtain ⟨h1, h2⟩ := max_lt_iff.mp h
    refine ⟨?_, h2.le⟩
    apply le_of_mul_le_mul_left _ (show 0 < 12 * L by positivity)
    unfold quantitativeCGrad
    linarith
  refine hg w (ball_barrier hf hz' (by linarith : 2 * ρ < 6 * L) ?_ w
    (mem_closedBall.mpr le_rfl))
  intro r hr hrρ hpre y hy
  have hb := ball_subset_ball (x := z) (hrρ.trans hρ.le)
  have hs (x) (hx : x ∈ ball z r) := hu.contDiffAt (isOpen_ball.mem_nhds (hb hx))
  have hh : ∀ x ∈ ball z r, ‖D (D u) x‖ ≤ 8 * k := by
    intro x hx
    obtain ⟨hgrad, hdist⟩ := hg x (hpre x hx)
    have hc := hcurv x (hb hx) (hdist.trans_lt (by linarith))
    linarith only [hc, norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature e (hs x hx) hgrad]
  have hm := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hs x hx).differentiableAt (by simp))
    (fun x hx ↦ (hg x (hpre x hx)).1) (mem_ball_self hr) hy
  rw [Real.norm_eq_abs] at hm
  have hm' := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ ((hs x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    hh (mem_ball_self hr) hy
  rw [hz, sub_zero] at hm'
  have hdist : ‖y - z‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hy).le.trans hrρ
  apply max_le
  · have hgrad := hm'.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hgrad hL.le,
      mul_le_mul_of_nonneg_right hcap (hr.le.trans hrρ), hr, hrρ]
  · rw [dist_eq_norm]
    linarith only [norm_frameGraphParam_sub_le e hm, hdist]

end LeanGeometry.Ilmanen1995
