module

import LeanGeometry.Geometry.Kahler.FiberVarianceAcceleration
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)

example {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) :
    IsSmoothChartField (fun e ↦ barAcceleration (Z e)) :=
  hZ.barAcceleration_field

assert_no_sorry LeanGeometry.Kahler.barAcceleration
assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField.barAcceleration_field
