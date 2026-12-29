module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardEndpoint
import Mathlib.Util.AssertNoSorry

/-! Complete radial gradients have global trajectories converging backwards to zeros. -/

open LeanGeometry.Kahler
open KAWA Bundle Manifold Set Filter
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn p γ univ :=
  hw.exists_global_gradient_curve_of_gradientSq hc p hp x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_gradient_curve_of_gradientSq

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hγ : hw.IsGradientCurveOn p γ univ) :
    ∃ y, Tendsto γ atBot (𝓝 y) ∧ p y = 0 :=
  hw.exists_tendsto_atBot_of_gradientSq hc p hp hγ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_tendsto_atBot_of_gradientSq
