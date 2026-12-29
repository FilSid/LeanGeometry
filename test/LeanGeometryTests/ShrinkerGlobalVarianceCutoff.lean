module

import LeanGeometry.Bridges.Kahler.GlobalVarianceCutoff
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex Matrix
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (χ : FunR) (u t : FunC)
    (ht : ∀ x, t x = (χ x : ℂ) ^ 2 * u x) (x : X) :
    let e := achart V x
    (-(hw.gradientSq χ x / 2)) * ‖u x‖ ^ 2 ≤
      (star (barCoeffs (u ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient t e (e.val x)).re :=
  hw.barEnergy_cutoff_lower χ u t ht x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barEnergy_cutoff_lower
