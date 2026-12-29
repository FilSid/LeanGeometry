module

import LeanGeometry.Geometry.Kahler.HorizontalTranslationLength
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Manifold Set
open scoped ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) {B : ℝ} (hp : ∀ x, hw.gradientSq p x ≤ B) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn p γ univ :=
  hw.exists_global_gradient_curve_of_bounded hc p hp x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_gradient_curve_of_bounded
