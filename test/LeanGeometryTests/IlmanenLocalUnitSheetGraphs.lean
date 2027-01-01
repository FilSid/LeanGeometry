module

import LeanGeometry.Ilmanen1995.LocalUnitSheetGraphs
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenLocalUnitSheetGraphs

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set

assert_no_sorry HasLocalUnitSheets
assert_no_sorry HasLocalUnitComponents.sheets
assert_no_sorry HasLocalUnitSheets.area
assert_no_sorry HasLocalUnitSheets.support_inter_ball
assert_no_sorry HasLocalUnitSheets.smooth_graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {a s η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

-- Only the sheet through the requested point needs to be chosen.
example (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    {z : E} (hz : z ∈ (surfaceVarifoldMass W).support ∩ ball p s) :
    ∃ j, HasUnitSmoothShrinkerGraphAt (V j) (ball p s) z := by
  rw [hc.support_inter_ball] at hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  exact ⟨j, hc.smooth_graph hg j hj⟩

example {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    (hc : HasLocalUnitComponents W θ p s V) (he : HasEmbeddedComponentSequence X p a s η V)
    (hη : 0 < η) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    HasUnitSmoothShrinkerGraphAt (V j) (ball p s) p :=
  (hc.sheets he hη).smooth_graph hg j ⟨(hc.2.2.1 j).1, mem_ball_self hc.1⟩

end LeanGeometryTests.IlmanenLocalUnitSheetGraphs
