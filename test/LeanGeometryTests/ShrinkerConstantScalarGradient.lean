module

import LeanGeometry.Geometry.Kahler.ConstantScalarGradient
import Mathlib.Util.AssertNoSorry

/-! Gradient composition and completeness for every affine speed law. -/

open LeanGeometry.Kahler KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f p : FunR)
    {g : ℝ → ℝ} {d : ℝ} (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (he : ⇑p =ᶠ[𝓝 (e.val.symm z)] g ∘ f) (hd : HasDerivAt g d (f (e.val.symm z))) :
    hw.chartGradient p e z = d • hw.chartGradient f e z :=
  hw.chartGradient_comp_of_eventuallyEq f p e hz he hd

example [T3Space X] (hw : IsPositiveForm w) (hc : IsCompleteMetric w) (f : FunR) {a c : ℝ}
    (hid : ∀ x, hw.gradientSq f x = 2 * a * f x - c) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ :=
  hw.exists_global_gradient_curve_of_affine_gradientSq hc f hid x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_comp_of_eventuallyEq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_gradient_curve_of_affine_gradientSq
