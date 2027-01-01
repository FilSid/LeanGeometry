module

import LeanGeometry.Ilmanen1995.SupportNormalCurvature
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSupportNormalCurvature

open LeanGeometry.Ilmanen1995
open MeasureTheory Metric Set

assert_no_sorry continuousAt_chartMaxNormalCurvature
assert_no_sorry supportMaxNormalCurvature
assert_no_sorry IsProjectedSurfaceChart.chartMaxNormalCurvature_eq
assert_no_sorry IsProjectedSurfaceChart.supportMaxNormalCurvature_eq
assert_no_sorry IsProjectedSurfaceChart.continuousWithinAt_supportMaxNormalCurvature
assert_no_sorry HasUnitSmoothShrinkerGraphAt.chartMaxNormalCurvature_eq
assert_no_sorry HasUnitSmoothShrinkerGraphAt.continuousWithinAt_supportMaxNormalCurvature
assert_no_sorry HasLocalUnitComponents.continuousOn_supportMaxNormalCurvature
assert_no_sorry HasLocalUnitComponents.frameGraphParam_curvature

local notation "P" => ℝ × ℝ

/-- On a compact half-ball, the curvature input to point selection is continuous
and reads off the second derivative extremum in any horizontal frame. -/
private theorem selectedCurvatureClient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E} {s : ℝ} {m : ℕ} {W : Measure (SurfaceVarifoldPoint E)}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {A : Set E}
    {τ : A → SurfacePlane E}
    (hc : HasLocalUnitComponents W θ p s V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ} {z : P} {r : ℝ}
    (hr : 0 < r) (hu : IsClassicalShrinkerGraphOn g (ball z r))
    (hi : frameGraphParam e g '' ball z r ⊆ (surfaceVarifoldMass (V j)).support)
    (hp : frameGraphParam e g z ∈ ball p s) (hz : fderiv ℝ g z = 0) :
    let S := (surfaceVarifoldMass (V j)).support
    ContinuousOn (supportMaxNormalCurvature S) (S ∩ closedBall p (s/2)) ∧
    IsGreatest ((fun v ↦ |fderiv ℝ (fderiv ℝ g) z v v|) '' {v : P | v.1 ^ 2 + v.2 ^ 2 = 1})
      (supportMaxNormalCurvature S (frameGraphParam e g z)) := by
  refine ⟨(hc.continuousOn_supportMaxNormalCurvature hg j).mono
    (inter_subset_inter_right _ (closedBall_subset_ball (half_lt_self hc.1))), ?_⟩
  have hr' := mem_ball_self (x := z) hr
  rw [← hc.frameGraphParam_curvature hg j e isOpen_ball hu.1 hi hr' hp]
  exact chartMaxNormalCurvature_horizontal e (hu.1.contDiffAt (isOpen_ball.mem_nhds hr')) hz

assert_no_sorry selectedCurvatureClient
end LeanGeometryTests.IlmanenSupportNormalCurvature
