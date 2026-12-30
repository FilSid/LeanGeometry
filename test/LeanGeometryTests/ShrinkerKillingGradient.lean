module

import LeanGeometry.Bridges.Kahler.ShrinkerKillingGradient
import Mathlib.Util.AssertNoSorry

/-! Check the speed estimate needed for continuation at either endpoint. -/

open LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

example (hw : IsPositiveForm w) {γ : ℝ → X} {U : Set ℝ} (hγ : hw.IsGradientCurveOn f γ U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s ↦ f (γ s)) (hw.gradientSq f (γ t)) t :=
  hγ.hasDerivAt_potential ht

example [T3Space X] (hw : IsPositiveForm w) (hc : IsCompleteMetric w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : ∀ x, hw.gradientSq f x ≤ a * f x + b) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ :=
  hw.exists_global_gradient_curve_of_gradientSq_le hc f ha hb x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsGradientCurveOn.hasDerivAt_potential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_gradient_curve_of_gradientSq_le
