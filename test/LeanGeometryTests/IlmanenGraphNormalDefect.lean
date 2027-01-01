module

import LeanGeometry.Ilmanen1995.GraphNormalDefect
import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenGraphNormalDefect

open LeanGeometry.Ilmanen1995

open LeanGeometry.Huisken1990 MeasureTheory Metric Set
open scoped InnerProductSpace ContDiff

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On each local unit component the same tangent-adapted graph works for
all smaller closed balls. The ambient center of the projection is `p`. -/
theorem unitComponent_graphDefect_area_client
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {r₀ : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p r₀ V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) :
    ∃ (ρ : ℝ) (u : Plane → ℝ),
      let z := frameCoord e p
      ρ ∈ Ioo 0 r₀ ∧ ContDiffOn ℝ ∞ u (ball z ρ) ∧
      frameGraphParam e u z = p ∧ fderiv ℝ u z = 0 ∧
      IsClassicalShrinkerGraphOn u (ball z ρ) ∧
      ∀ L ∈ Ioo 0 ρ,
        frameGraphParam e u '' closedBall z L ⊆
          (surfaceVarifoldMass (V j)).support ∩ ball p r₀ ∧
        (∫ x in closedBall z L, (fderiv ℝ u x (x-z) - (u x-u z))^2) ≤
          √(1 + (1/2 : ℝ)^2) * ∫ q in frameGraphParam e u '' closedBall z L,
            ‖chartNormalPosition (frameGraphParam e u) frame p (frameCoord e q)‖^2 ∂μHE[2] := by
  obtain ⟨ρ, _, u, hρ, hr, _, hu, hp, h0, hclass, hs, _, _, him⟩ :=
    hc.quantitative_center_graph hg j e hTan
  refine ⟨ρ, u, ⟨hρ, hr⟩, hu, hp, h0, hclass, ?_⟩
  intro L hL
  have hB : closedBall (frameCoord e p) L ⊆ ball (frameCoord e p) ρ := closedBall_subset_ball hL.2
  refine ⟨image_subset_iff.mpr (fun x hx ↦ him x (hB hx)), ?_⟩
  have h := integral_graphDefect_sq_le_mul_graphArea_normal_sq e isOpen_ball
    (hu.of_le (by simp)) hB (fun x hx ↦ (hs x (hB hx)).trans quantitativeCGrad_bounds.2)
  rw [hp] at h
  exact h

assert_no_sorry surfaceDensity_frameGraphParam_eq
assert_no_sorry surfaceDensity_frameGraphParam_le
assert_no_sorry graphDefect_sq_eq_density_sq_mul_normal_sq
assert_no_sorry graphDefect_sq_le_mul_surfaceDensity_normal_sq
assert_no_sorry integral_graphDefect_sq_le_mul_integral_density_normal_sq
assert_no_sorry map_frameCoord_restrict_frameGraphParam_area
assert_no_sorry integral_frameCoord_frameGraphParam_area
assert_no_sorry integral_graphDefect_sq_le_mul_graphArea_normal_sq
assert_no_sorry unitComponent_graphDefect_area_client


end LeanGeometryTests.IlmanenGraphNormalDefect
