module

public import LeanGeometry.Ilmanen1995.PlaneSheetSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coarse interior curvature for a unit sheet of any codimension -/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Set Metric Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- The almost-unit mass ratio controls the first curvature scale using
only the weak marked measure, including at immersed crossings. -/
public theorem HasLocalUnitSheets.intrinsic_plane_curvature_le
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2) :
    ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ := by
  have hs := hc.1
  have hε₀ : 0 ≤ ε := (show 0 ≤ s * (‖p‖ + s) by positivity).trans hsmall
  refine hc.plane_selection_of_radial_moment hg j hs le_rfl
    (closedBall_subset_ball (half_lt_self hs)) hsmall hε (by positivity) hδ hδ' herr
    ?_
  intro q hq L hL hsize
  have hdist : 0 ≤ dist q p := dist_nonneg
  have hqbound : ‖q‖ + 7*L/4 ≤ ‖p‖ + s := by
    linarith [norm_sub_norm_le q p, dist_eq_norm q p]
  have hball : ball q (7*L/4) ⊆ ball p s := by
    intro w hw
    exact mem_ball.mpr (by linarith [dist_triangle w q p, mem_ball.mp hw])
  have he := hc.radialExcess_le hη j hq.1 ⟨by positivity, by linarith⟩ hball
  have hcost : 7*L/4 * (‖q‖ + 7*L/4) ≤ ε / 128 := by
    have h1 : 7*L/4 ≤ s / 128 := by linarith
    have h2 := mul_le_mul h1 hqbound (by positivity) (by positivity)
    linarith
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
  have hq' := mul_le_mul_of_nonneg_left hcost (show 0 ≤ π * L^4 by positivity)
  linarith only [hq', show 0 ≤ π * L^4 * η by positivity, show 0 ≤ π * L^4 * ε by positivity]

end LeanGeometry.Ilmanen1995
