module

import LeanGeometry.Geometry.Kahler.GradientMovingCurve
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter Set KAWA Real
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hΦ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (a b : ℝ) (e : Chart n X) {s : ℝ → ℝ} {γ : ℝ → V} {v : V} {t r : ℝ}
    (hs : HasDerivAt s r t) (hγ : HasDerivAt γ v t) (hz : γ t ∈ e.val.target)
    (hreg : ∀ q : Chart n X, Φ (s t) (e.val.symm (γ t)) ∈ q.val.source →
      let P := fun u ↦ q.val ∘ Φ u ∘ e.val.symm
      ContDiffAt ℂ 2 (P (s t)) (γ t) ∧ ContDiffAt ℝ 2 (Function.uncurry P) (s t, γ t)) :
    let F (u : ℝ) (y : V) := exp (-2 * a * u) * (f (Φ u (e.val.symm y)) + b)
    let Q := hw.chartGradient f e (γ t)
    HasDerivAt (fun u ↦ F (s u) (γ u))
      (fderiv ℝ (F (s t)) (γ t) (v + r • Q) - r * (2 * a * F (s t) (γ t))) t :=
  hw.hasDerivAt_rescaled_potential_curve f Φ hΦ a b e hs hγ hz hreg

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_rescaled_potential_curve
