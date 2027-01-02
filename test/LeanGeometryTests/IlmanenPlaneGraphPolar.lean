module

import LeanGeometry.Ilmanen1995.PlaneGraphPolar
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPlaneGraphPolar

open LeanGeometry.Ilmanen1995
open Set Metric MeasureTheory Real
open scoped InnerProductSpace

assert_no_sorry IsPlaneShrinkerGraphOn.planeCoords_hessian
assert_no_sorry IsPlaneShrinkerGraphOn.trace_error
assert_no_sorry IsPlaneShrinkerGraphOn.inverse_trace_eq
assert_no_sorry IsPlaneShrinkerGraphOn.directional_trace_error
assert_no_sorry PrescribedMode.plane_graph_trace_oscillation
assert_no_sorry PrescribedMode.plane_curvature_sq_le_of_planar_defect
assert_no_sorry PrescribedMode.selected_plane_curvature_le

open LeanGeometry.Ilmanen1995.PrescribedMode

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1,0) : P)

/-- A horizontal graph based at zero with no directional defect cannot
have a nonzero maximal second derivative in its first direction. -/
private theorem flatDirection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : P → E} {e : Fin 2 → E} {L : ℝ}
    (hL : 0 < L) (hscale : L^2 ≤ 1/1024)
    (hF : IsPlaneShrinkerGraphOn e F (ball 0 (2*L))) (h₀ : F 0 = 0)
    (hz : D F 0 = planeLift e) (hcap : L * ‖D (D F) 0 e₁ e₁‖ ≤ 1/256)
    (hH : ∀ y ∈ ball (0 : P) L, ‖D (D F) y‖ ≤ 8 * ‖D (D F) 0 e₁ e₁‖)
    (hE : ∀ n : E, ‖n‖ = 1 →
      (∫ y in closedBall (0 : P) L, defect ((innerSL ℝ n) ∘ F) 0 y ^ 2) = 0) :
    D (D F) 0 e₁ e₁ = 0 := by
  have h := plane_curvature_sq_le_of_planar_defect (ε := 0) (η := 0)
    hL (mul_nonneg hL.le (norm_nonneg _)) hcap hF hz rfl
    (fun y hy ↦ by linarith only [mul_le_mul_of_nonneg_left (hH y hy) hL.le])
    (by simpa using hscale) (by simp [h₀]) le_rfl (fun n hn ↦ by rw [hE n hn]; simp)
  simpa [sq_nonpos_iff, hL.ne'] using h

assert_no_sorry flatDirection
end LeanGeometryTests.IlmanenPlaneGraphPolar
