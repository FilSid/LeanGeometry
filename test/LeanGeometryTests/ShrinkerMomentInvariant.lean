module

import LeanGeometry.Bridges.Kahler.ShrinkerMomentInvariant
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler LeanGeometry KAWA Set
open scoped ContDiff Manifold

variable {n k : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

section Flows

variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) (f u : FunR) (q : Chart n X) {z : V} (hz : z ∈ q.val.target) :
    fderiv ℝ (u ∘ q.val.symm) z (Complex.I • hw.chartGradient f q z) =
      -fderiv ℝ (f ∘ q.val.symm) z (Complex.I • hw.chartGradient u q z) :=
  hw.fderiv_rotated_gradient_skew f u q hz

example (hw : IsPositiveForm w) (f u : FunR) (Φ Ψ : Flow ℝ X)
    (hΦ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΨ : ∀ x, hw.IsRotatedGradientCurveOn u (fun t ↦ Ψ t x) univ)
    (hf : ∀ t x, f (Ψ t x) = f x) (t : ℝ) (x : X) :
    u (Φ t x) = u x :=
  hw.invariant_of_rotated_gradient_flow f u Φ Ψ hΦ hΨ hf t x

end Flows

section Closure

variable [EMetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {Φ : Flow ℝ X} {hi : ∀ t, Isometry (Φ t)}
    {e : isometricFlowClosure Φ hi ≃ₜ* (Fin k → Circle)}
    {μ : X → (Fin k → ℝ) →L[ℝ] ℝ}

example {hs : IsKahlerRicciShrinker w f a} (h : hs.IsTorusMoment e μ)
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (g : isometricFlowClosure Φ hi) (x : X) : μ (g • x) = μ x :=
  h.moment_invariant hγ g x

end Closure

variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

-- Use the soliton metric and its actual flow, without assuming a torus or a moment map.
example (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (m : ℕ)
        (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) (ξ : Fin m → ℝ)
        (μ : X → (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      DenseRange (torusOneParameter ξ) ∧
      (∀ t, e.symm (torusOneParameter ξ t) = isometricFlowClosure.time Φ hi t) ∧
      hs.IsTorusMoment e μ ∧ (∀ x, μ x ξ = f x - c) ∧ IsProperMap μ ∧
      ∀ (g : isometricFlowClosure Φ hi) (x : X), μ (g • x) = μ x := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, m, e, ξ, μ, c, hγ, hd, ht, h, hf, -, -, hproper, -⟩ :=
    hs.exists_rotated_gradient_momentMap
  exact ⟨Φ, hi, m, e, ξ, μ, c, hγ, hd, ht, h, hf, hproper, h.moment_invariant hγ⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_rotated_gradient_skew
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.invariant_of_rotated_gradient_flow
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.moment_invariant
