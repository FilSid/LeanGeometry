module

public import LeanGeometry.Ilmanen1995.RadialExcess
public import LeanGeometry.Ilmanen1995.LocalUnitSheetGraphs

/-! # Radial excess bound for weak limits of embedded cuts -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {s L η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ}

/-- For every marked component through the chosen center, the almost-unit
area bound of the sheet controls the limiting normal displacement. -/
public theorem HasLocalUnitSheets.radialExcess_le
    (hc : HasLocalUnitSheets W θ p s η V)
    (hη : 0 < η) (j : Fin m)
    (hz : z ∈ (surfaceVarifoldMass (V j)).support)
    (hL : L ∈ Ioc 0 s) (hSub : ball z L ⊆ ball p s) :
    (∫ q in Prod.fst ⁻¹' ball z L, ‖(q.1 - z) - q.2.val (q.1 - z)‖ ^ 2 ∂(V j)) ≤
      2 * Real.pi * L ^ 4 * (η + L * (‖z‖ + L)) := by
  have hzs := hSub (mem_ball_self hL.1)
  obtain ⟨_, hW, hd⟩ := hc.2.2.1 j
  exact hW.radialExcess_le_of_mass_le hSub hL.1 (hd z hzs hz) le_rfl hη.le
    ((hc.2.2.1 j).1 z hzs L hL)

end LeanGeometry.Ilmanen1995
