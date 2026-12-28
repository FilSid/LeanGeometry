module

import LeanGeometry.Geometry.Kahler.AmbientVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory Set Real
open scoped ENNReal

example {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {j : X → Y} (hj : Measurable j) (hr : MeasurableSet (range j))
    {F : Y → ℝ} (hc : Continuous F) {f : X → ℝ} (hf : ∀ x, F (j x) = f x)
    {V Ω : Measure X} (hm : IsFiniteMeasure
      (V.withDensity fun x ↦ ENNReal.ofReal (exp (-f x))))
    {b : ℝ} (he : V = ENNReal.ofReal (exp (-b)) • Ω) :
    V.map j = ENNReal.ofReal (exp (-b)) • Ω.map j ∧
      V.map j (range j)ᶜ = 0 ∧ Ω.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (V.map j) ∧ IsFiniteMeasureOnCompacts (Ω.map j) := by
  exact finite_ambient_volumes hj hr hc hf hm he

assert_no_sorry LeanGeometry.Kahler.finite_ambient_volumes
