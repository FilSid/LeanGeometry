module

public import LeanGeometry.Ilmanen1995.SheetGraphRadialExcess
public import LeanGeometry.Ilmanen1995.PrescribedGraphBounds
public import LeanGeometry.Ilmanen1995.PrescribedPolar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Prescribed-scale curvature control on a component with graphs

All uses of the rough graph Hessian, slope, height and energy estimates
come from the component and the graph over the tangent plane. A graph of
the indicated size still has to be constructed at the selected point.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- For (23), given a continuous normal curvature function on one sheet, it
suffices to supply tangent graphs at the selected scales. Neither principal
axes, nor a bound on chart derivatives, nor a defect estimate is required
from the graph provider. -/
public theorem HasLocalUnitSheets.selected_curvature_le
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m)
    {k : E → ℝ}
    (hk : ContinuousOn k ((surfaceVarifoldMass (V j)).support ∩ closedBall p (s/2)))
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hchart : ∀ q ∈ (surfaceVarifoldMass (V j)).support ∩ closedBall p (s/2),
      ∀ L : ℝ, 0 < L → 256 * L ≤ s / 2 - dist q p →
      0 < k q → L * k q ≤ 1/256 →
      (∀ y ∈ (surfaceVarifoldMass (V j)).support ∩ ball q (8 * L), k y ≤ 2 * k q) →
      ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (z : P) (g : P → ℝ),
        frameGraphParam e g z = q ∧ D g z = 0 ∧
        IsClassicalShrinkerGraphOn g (ball z (3 * L)) ∧
        frameGraphParam e g '' ball z (3 * L) ⊆ (surfaceVarifoldMass (V j)).support ∧
        ∀ y ∈ ball z (3 * L), dist (frameGraphParam e g y) q < 8 * L →
          chartMaxNormalCurvature (frameGraphParam e g) y = k (frameGraphParam e g y)) :
    ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4), s * k x ≤ 2048 * δ := by
  let S := (surfaceVarifoldMass (V j)).support ∩ closedBall p (s/2)
  have hs := hc.1
  have hS : IsCompact S := (isCompact_closedBall p (s/2)).inter_left Measure.isClosed_support
  have hε₀ : 0 ≤ ε := (show 0 ≤ s * (‖p‖ + s) by positivity).trans hsmall
  intro x hx
  refine PrescribedMode.selected_curvature_le hS hk hs
    (le_add_of_nonneg_left (norm_nonneg p)) hsmall hε (by positivity) hδ hδ' herr ?_ x
    ⟨⟨hx.1, mem_closedBall.mpr (by linarith [mem_ball.mp hx.2])⟩, hx.2⟩
  intro q hq L hL hsize hkq hcap hloc
  have hdist : 0 ≤ dist q p := dist_nonneg
  have hqbound : ‖q‖ + 3 * L ≤ ‖p‖ + s := by
    linarith [norm_sub_norm_le q p, dist_eq_norm q p]
  have hb (y : E) (hy : dist y q < 8 * L) : dist y p < s/2 := by
    linarith [dist_triangle y q p]
  have hd (y : E) (hy : y ∈ (surfaceVarifoldMass (V j)).support ∩ ball q (8 * L)) :
      k y ≤ 2 * k q :=
    hloc y ⟨⟨hy.1, mem_closedBall.mpr (hb y (mem_ball.mp hy.2)).le⟩, hy.2⟩
  obtain ⟨e, z, g, hp, hz, hclass, hi, hcurv⟩ := hchart q hq L hL hsize hkq hcap hd
  have h0 : chartMaxNormalCurvature (frameGraphParam e g) z = k q := by
    rw [hcurv z (mem_ball_self (by positivity)) (by rw [hp, dist_self]; positivity), hp]
  obtain ⟨b, w, u, hw, hv, hwq, hsub, hu, hzero, h11, _, _, _, hH, hbound⟩ :=
    exists_principal_graph_of_ambient_curvature_doubling e
      (show ‖q‖ ≤ ‖p‖ + s by linarith) hL hcap hclass hp hz h0 (by
        intro y hy hyq
        rw [hcurv y hy (by linarith)]
        exact hd _ ⟨hi (mem_image_of_mem _ hy), mem_ball.mpr (by linarith)⟩)
  refine ⟨w, u, hw, hv, hu, hzero, h11, hH, ?_⟩
  have hB : closedBall w L ⊆ ball w (2 * L) := closedBall_subset_ball (by linarith)
  have hslope : ∀ y ∈ closedBall w L, ‖D u y‖ ≤ quantitativeCGrad := by
    rw [← closure_ball w hL.ne']
    have hd' := hu.1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
    exact fun _ hy ↦ le_on_closure (fun y hy ↦ (hbound y hy).1.le)
      (hd'.norm.mono (by rw [closure_ball w hL.ne']; exact hB)) continuousOn_const hy
  have hin : ball (frameGraphParam b u w) (3 * L) ⊆ ball p s := by
    rw [hwq]
    intro y hy
    exact mem_ball.mpr ((hb y (by linarith [mem_ball.mp hy])).trans (half_lt_self hs))
  have hE := hc.graphDefect_le hg hη j b isOpen_ball (hu.1.of_le (by norm_num))
    (hsub.trans hi) hL hB hslope (by linarith) hin
  rw [hwq] at hE
  have hcost : 3 * L * (‖q‖ + 3 * L) ≤ ε / 128 := by
    have h1 : 3 * L ≤ s / 128 := by linarith
    have h2 := mul_le_mul h1 hqbound (by positivity) (by positivity)
    linarith
  exact hE.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right hcost η) (by norm_num)) Real.pi_pos.le) (by positivity))

end LeanGeometry.Ilmanen1995
