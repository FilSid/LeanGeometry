module

import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f p q : FunR) (x : X) :
    hw.driftLaplacian f (p * q) x = p x * hw.driftLaplacian f q x +
      q x * hw.driftLaplacian f p x + 2 * hw.gradientPair p q x :=
  hw.driftLaplacian_mul f p q x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_mul
