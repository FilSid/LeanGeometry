module

import LeanGeometry.Geometry.Kahler.PotentialTrace
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w)
    {b : ↥(closedForms n X)} {a : ℝ} (he : hw.ricci + b = a • w) (x : X) :
    preferredTrace w b.val x = n * a - hw.scalar x := by
  exact hw.preferredTrace_of_ricci_add he x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.preferredTrace_of_ricci_add
