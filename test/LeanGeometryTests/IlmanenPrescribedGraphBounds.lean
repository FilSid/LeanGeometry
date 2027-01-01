module

import LeanGeometry.Ilmanen1995.PrescribedGraphBounds
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPrescribedGraphBounds

open LeanGeometry.Ilmanen1995
open Metric Set
open scoped InnerProductSpace

assert_no_sorry graph_bounds_of_ambient_curvature_doubling
assert_no_sorry frameGraphParam_principal_axes
assert_no_sorry frameGraphParam_coord_norm_le
assert_no_sorry exists_principal_graph_of_ambient_curvature_doubling

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)

/-- Obtain the point-selection analytic inputs from an unoriented horizontal
chart with curvature readout. Only the integral estimate is separate. -/
private theorem principalInputs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 3) ℝ E)
    {q : E} {R L : ℝ} {k : E → ℝ} {S : Set E} {g : P → ℝ} {z : P}
    (hq : ‖q‖ ≤ R) (hL : 0 < L) (hcap : L * k q ≤ 1/256)
    (hg : IsClassicalShrinkerGraphOn g (ball z (3 * L)))
    (hp : frameGraphParam e g z = q) (hz : D g z = 0)
    (hread : ∀ y ∈ ball z (3 * L), frameGraphParam e g y ∈ S ∧
      chartMaxNormalCurvature (frameGraphParam e g) y = k (frameGraphParam e g y))
    (hk : ∀ x ∈ S ∩ ball q (4 * L), k x ≤ 2 * k q) :
    ∃ (w : P) (u : P → ℝ), ‖w‖ ≤ R ∧ |u w| ≤ R ∧
      IsClassicalShrinkerGraphOn u (ball w (2 * L)) ∧ D u w = 0 ∧
      D (D u) w e₁ e₁ = k q ∧ (∀ y ∈ ball w L, ‖D (D u) y‖ ≤ 8 * k q) := by
  have hc := (hread z (mem_ball_self (by positivity))).2.trans (congrArg k hp)
  obtain ⟨_, w, u, hw, hu, _, _, hclass, hzero, h11, _, _, _, hH, _⟩ :=
    exists_principal_graph_of_ambient_curvature_doubling e hq hL hcap hg hp hz hc
      (fun y hy hyq ↦ (hread y hy).2.trans_le (hk _ ⟨(hread y hy).1, mem_ball.mpr hyq⟩))
  exact ⟨w, u, hw, hu, hclass, hzero, h11, hH⟩

assert_no_sorry principalInputs
end LeanGeometryTests.IlmanenPrescribedGraphBounds
