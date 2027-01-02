module

import LeanGeometry.Ilmanen1995.PlaneGraphBounds
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPlaneGraphBounds

open LeanGeometry.Ilmanen1995 Metric Set

assert_no_sorry IsPlaneShrinkerGraphOn.vertical_le_normal
assert_no_sorry IsPlaneShrinkerGraphOn.metric_unit_le
assert_no_sorry IsPlaneShrinkerGraphOn.hessian_le
assert_no_sorry plane_graph_bounds_3L

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

-- The patch used for energy comparison stays strictly within the given
-- ambient curvature window, even on the closed parameter ball.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L k : ℝ} {e : Fin 2 → E} {F : P → E} {z : P}
    (hL : 0 < L) (hk : 0 < k) (hcap : L * k ≤ 1/256)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (3*L))) (hz : D F z = planeLift e)
    (hbound : ∀ y ∈ ball z (3*L), dist (F y) (F z) < 8 * L → chartMaxNormalCurvature F y ≤ 2 * k) :
    F '' closedBall z L ⊆ ball (F z) (8*L) ∧ ∀ y ∈ closedBall z L, ‖D (D F) y‖ ≤ 8 * k := by
  have hh := plane_graph_bounds_3L hL hk hcap le_rfl hF hz hbound
  have hb : closedBall z L ⊆ ball z (3*L) := closedBall_subset_ball (by linarith)
  refine ⟨?_, fun y hy ↦ (hh y (hb hy)).2.2⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mem_ball.mpr ((hh y (hb hy)).2.1.trans_lt (by linarith))

end LeanGeometryTests.IlmanenPlaneGraphBounds
