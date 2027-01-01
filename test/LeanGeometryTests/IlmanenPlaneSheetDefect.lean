module

import LeanGeometry.Ilmanen1995.PlaneSheetDefect
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPlaneSheetDefect

open LeanGeometry.Ilmanen1995 Metric MeasureTheory Set
open scoped InnerProductSpace

assert_no_sorry IsPlaneShrinkerGraphOn.projectedChart
assert_no_sorry IsPlaneShrinkerGraphOn.defect_le
assert_no_sorry IsPlaneShrinkerGraphOn.map_restrict_graph_area
assert_no_sorry IsPlaneShrinkerGraphOn.one_le_surfaceDensity
assert_no_sorry IsPlaneShrinkerGraphOn.differential_le
assert_no_sorry HasLocalUnitSheets.plane_defect_le

local notation "P" => ℝ × ℝ

-- An actual call for every unit direction on a piece with zero excess.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    {e : Fin 2 → E} {F : P → E} {U : Set P} {z : P} {L : ℝ}
    (hU : IsOpen U) (hF : IsPlaneShrinkerGraphOn e F U)
    (hi : F '' U ⊆ (surfaceVarifoldMass (V j)).support)
    (hB : closedBall z L ⊆ U) (hb : F '' closedBall z L ⊆ ball p s)
    (hs : ∀ x ∈ closedBall z L, ‖fderiv ℝ F x - planeLift e‖ ≤ quantitativeCGrad)
    (hz : (∫ q in Prod.fst ⁻¹' (F '' closedBall z L),
        ‖(q.1 - F z) - q.2.val (q.1 - F z)‖ ^ 2 ∂(V j)) = 0) :
    ∀ n : E, ‖n‖ = 1 →
      (∫ x in closedBall z L, PrescribedMode.defect ((innerSL ℝ n) ∘ F) z x ^ 2) = 0 := by
  intro n hn
  have ht := hc.plane_defect_le hg j hU hF hi hB hb hs n hn
  rw [hz, mul_zero] at ht
  exact le_antisymm ht (integral_nonneg fun _ ↦ sq_nonneg _)

end LeanGeometryTests.IlmanenPlaneSheetDefect
