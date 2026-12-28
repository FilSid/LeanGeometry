module

import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Util.AssertNoSorry

/-! Joint application to the Kähler form and the potential in one chart. -/

open LeanGeometry.Kahler KAWA Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    let U := hw.chartGradient f e
    let Y := I • U
    let D := fun A : V → V ↦ fderiv ℝ (w.val e) z (A z) ![u, v] +
      w.val e z ![fderiv ℝ A z u, v] + w.val e z ![u, fderiv ℝ A z v]
    D U = 2 * (ddC n X f).val e z ![u, v] ∧
    D Y = 0 ∧ fderiv ℝ (f ∘ e.val.symm) z (Y z) = 0 :=
  ⟨(hw.gradient_cartan f e hz u v).symm, (hw.rotated_gradient_cartan f e hz u v).symm,
    hw.chartGradient_rotated_zero f e hz⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradient_cartan
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rotated_gradient_cartan
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_rotated_zero
