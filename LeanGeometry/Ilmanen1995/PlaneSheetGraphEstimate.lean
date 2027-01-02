module

public import LeanGeometry.Ilmanen1995.PlaneHeight
public import LeanGeometry.Ilmanen1995.PlaneSheetExhaustion
public import LeanGeometry.Ilmanen1995.PlaneSheetSmooth
public import LeanGeometry.Ilmanen1995.UnitGraphEstimates
import all LeanGeometry.Ilmanen1995.SheetGraphEstimate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform whole-sheet estimates over an arbitrary tangent plane -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s r ε : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- The coarse estimate supplies the graph radius, while the improved
curvature bound determines the budget. Neither step counts normal directions. -/
public theorem HasLocalUnitSheets.plane_graph_estimate_of_curvatures
    (hc : HasLocalUnitSheets W θ p s (1/10^14) V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hε : ε ∈ Ioc 0 (1/10^14 : ℝ))
    (hrough : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * (1/512))
    (hcurv : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/16),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 137438953472 * ε)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/32)) (hr : r ∈ Icc s 1) :
    ∃ (L : Submodule ℝ E) (H : L → E), HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support
      q L H r (s / 102400) ((3 + 8192 * (r / s)) * 67108864 * ε) := by
  have hs := hc.1
  have hε₀ := hε.1
  obtain ⟨e, F, hp, hz, hF, hi, hslope, _, hcover⟩ :=
    hc.prescribed_plane_graph_of_curvature hg j (by norm_num) le_rfl hrough
      ⟨hq.1, ball_subset_ball (by linarith : s/32 ≤ s/8) hq.2⟩
  let t := s / 102400
  let z := planeCoords e q
  have ht : 0 < t := by unfold t; positivity
  have hsub : ball z t ⊆ ball z (3 * (s / 1024)) := ball_subset_ball (by unfold t; linarith)
  have him := (image_mono hsub).trans hi
  have hwin (y) (hy : y ∈ ball z t) : F y ∈ ball p (s/16) := by
    have hm := (convex_ball z t).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hF.2.1.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt
        (by norm_num))
      (fun x hx ↦ hF.differential_le isOpen_ball (hsub hx) (hslope x (hsub hx)))
      (mem_ball_self ht) hy
    rw [show F z = q from hp, ← dist_eq_norm, ← dist_eq_norm] at hm
    have hyt : dist y z < s / 102400 := mem_ball.mp hy
    exact mem_ball.mpr (by linarith [dist_triangle (F y) q p, mem_ball.mp hq.2])
  have hpatch (y) (hy : y ∈ ball z t) : HasUnitSmoothShrinkerGraphAt (V j) (ball p s) (F y) :=
    hc.smooth_graph hg j ⟨him (mem_image_of_mem _ hy),
      ball_subset_ball (by linarith : s/16 ≤ s) (hwin y hy)⟩
  have hsm := (hF.mono hsub).smooth_on_sheet isOpen_ball him
    (fun y hy ↦ hslope y (hsub hy)) hpatch
  let δ := 67108864 * ε
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hH (y) (hy : y ∈ ball z t) : ‖D (D F) y‖ ≤ 8192 * δ / s := by
    have h := hF.hessian_le isOpen_ball (hsub hy) (hslope y (hsub hy))
    rw [(hpatch y hy).chartMaxNormalCurvature_eq
      (hF.2.1.contDiffAt (isOpen_ball.mem_nhds (hsub hy))) (hF.injective_fderiv isOpen_ball (hsub hy))
      ((isOpen_ball.eventually_mem hy).mono fun _ hw ↦ him (mem_image_of_mem _ hw))] at h
    apply (le_div_iff₀' hs).mpr
    unfold δ
    linarith only [mul_le_mul_of_nonneg_left h hs.le,
      hcurv _ ⟨him (mem_image_of_mem _ hy), hwin y hy⟩]
  have hcov : (surfaceVarifoldMass (V j)).support ∩ ball q t ⊆ F '' ball z t := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hcover hx
    have he : planeCoords e x = y := hyx ▸ hF.2.2.1 y hy
    refine ⟨y, mem_ball.mpr ?_, hyx⟩
    rw [← he, dist_eq_norm, show z = _ from rfl, ← map_sub]
    exact (norm_planeCoords_le hF.1 _).trans_lt (by rw [← dist_eq_norm]; exact mem_ball.mp hx.2)
  obtain ⟨L, H, hL, h0, hd, hh, hn, hI, hC⟩ :=
    exists_normal_height_of_plane_patch ht hF.1 hsm hp hz (hF.mono hsub).2.2.1
      (by positivity) hH him hcov
  obtain ⟨h₁, h₂, h₃, Ω, ho, h₄, h₅, h₆, h₇, h₈, hb⟩ := prescribed_budget hs hr.1 hδ
    (by unfold δ; linarith [hε.2]) hL h0 hd hh hn hI hC
  refine ⟨L, H, h₁, h₂, h₃, Ω, ho, h₄, h₅, h₆, h₇, h₈, ?_⟩
  intro a ha b hb' c hc' d hd'
  refine (hb a ha b hb' c hc' d hd').trans ?_
  rw [mul_assoc (3 + 8192 * (r / s))]
  exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) hδ

end LeanGeometry.Ilmanen1995
