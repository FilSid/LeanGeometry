module

import LeanGeometry.Geometry.Kahler.HorizontalFlowLimit
import Mathlib.Util.AssertNoSorry

/-! The backward endpoint varies continuously even when the initial point moves. -/

open LeanGeometry.Kahler
open KAWA Manifold Set Filter
open scoped ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ) :
    ∃ R : X → X, Continuous R ∧
      (∀ x, Tendsto (fun a : ℝ × X ↦ Ψ a.1 a.2) (atBot ×ˢ 𝓝 x) (𝓝 (R x))) ∧
      (∀ x, p (R x) = 0) ∧ (∀ x, p x = 0 → R x = x) ∧ (∀ t x, R (Ψ t x) = R x) :=
  hw.exists_continuous_retraction_of_gradientSq hc p hp Ψ hγ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_continuous_retraction_of_gradientSq
