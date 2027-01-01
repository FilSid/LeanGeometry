module

public import LeanGeometry.Ilmanen1995.PlaneSheetCurvature
public import LeanGeometry.Ilmanen1995.PlaneRadialControl
public import LeanGeometry.Ilmanen1995.PlaneSheetExhaustion
public import LeanGeometry.Ilmanen1995.SheetRadialVariation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Energy improvement in arbitrary codimension

First fix a single coarse area tolerance to get a uniform radius. At
the new scale use the independent curvature energy measure, keeping
the reported linear estimate uniform over the ambient dimension.
-/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Set Metric
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s ε : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {ν Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

private theorem coarse_threshold (hε : ε ∈ Ioc 0 (1/10^14 : ℝ)) :
    ε ^ 2 + 2048 * (324 * (1/10^14 + ε / 128)) ≤ (1/512 : ℝ)^2 := by
  linarith [hε.2, pow_le_pow_left₀ hε.1.le hε.2 2]

private theorem radial_budget {L : ℝ} :
    4 * (4624 * (7 * L / 2)^4 * ε^2) ≤ Real.pi * (1048576 * ε^2) * L^4 := by
  have hπ : 4 * 4624 * (7/2:ℝ)^4 ≤ Real.pi * 1048576 := by linarith [Real.pi_gt_three]
  linarith only [mul_le_mul_of_nonneg_right hπ (show 0 ≤ ε^2 * L^4 by positivity)]

/-- The intrinsic curvature on the inner ball of a unit sheet is controlled
at the prescribed scale by the independent drift and curvature tolerance. -/
public theorem HasLocalUnitSheets.improved_intrinsic_plane_curvature_le
    (hc : HasLocalUnitSheets W θ p s (1/10^14) V) (hg : HasSurfaceTangentGraph W A θ τ)
    (hm : HasMaterialSheetLimits S p s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    (j : Fin m) (hε : ε ∈ Ioc 0 (1/10^14 : ℝ))
    (hsmall : s * (‖p‖ + s) ≤ ε) (hΛ : Λ (closedBall p s) < ENNReal.ofReal (ε^2)) :
    ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/16),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 137438953472 * ε := by
  intro x hx
  have hs := hc.1
  have hε' : ε ≤ 1/1024 := by linarith [hε.2]
  have hc₀ := hc.intrinsic_plane_curvature_le hg (by norm_num) j hsmall hε' (by norm_num)
    le_rfl (coarse_threshold hε)
  let r := s / 1024
  have hr : 0 < r := by unfold r; positivity
  have hinner : closedBall x (r/2) ⊆ ball p (s/8) := by
    intro q hq
    rw [mem_ball]
    unfold r at hq
    linarith [mem_closedBall.mp hq, mem_ball.mp hx.2, dist_triangle q x p]
  have houter := hinner.trans (ball_subset_ball (by linarith : s/8 ≤ s))
  have hgoal : r * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤
      2048 * (65536 * ε) := by
    refine hc.plane_selection_of_radial_moment hg j hr (by unfold r; linarith) houter
      hsmall hε' (α := 1048576 * ε^2) (by positivity)
      (by linarith [hε.1]) (by linarith [hε.2]) (by linarith [sq_nonneg ε]) ?_ x
      ⟨hx.1, mem_ball_self (by positivity)⟩
    intro q hq L hL hsize
    let R := 7*L/2
    have hR : 0 < R := by unfold R; positivity
    have hR' : R ≤ s/102400 := by
      unfold R
      unfold r at hsize
      linarith [dist_nonneg (x := q) (y := x)]
    have hball : closedBall q R ⊆ ball p s := by
      intro a ha
      unfold R at ha
      exact houter (mem_closedBall.mpr (by linarith [mem_closedBall.mp ha, dist_triangle a q x]))
    obtain ⟨e,G,hp,hz,hG,hi,_,hH,hcover⟩ := hc.prescribed_plane_graph_of_curvature hg j
      (by norm_num) le_rfl hc₀ ⟨hq.1,hinner hq.2⟩
    have hslope := hc.ae_small_plane_radial_normal hg j hp hz hG hi
      (fun y hy ↦ by linarith only [hH y hy]) hcover hR'
    let := hc.2.1.1 j
    have hmass (a : ℝ) (ha : a ∈ Ioc 0 R) :
        (surfaceVarifoldMass (V j)).real (ball q a) ≤ Real.pi * 2 * a^2 := by
      have ha' : a ∈ Ioc 0 s := ⟨ha.1, by linarith [ha.2]⟩
      exact ((hc.2.2.1 j).1 q (houter hq.2) a ha').trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _))
    have hE := hm.integral_radialExcess_le hsel j hR (ball_subset_closedBall.trans hball)
      ((measure_mono (hball.trans ball_subset_closedBall)).trans_lt hΛ) hmass hslope
    rw [show R / 2 = 7*L/4 by unfold R; ring] at hE
    exact (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 4)).trans radial_budget
  unfold r at hgoal
  linarith only [hgoal]

end LeanGeometry.Ilmanen1995
