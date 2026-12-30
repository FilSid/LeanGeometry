module

import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosure
import LeanGeometry.Bridges.Kahler.ShrinkerKillingFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

section
variable [EMetricSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example {T : Type*} [TopologicalSpace T] [AddGroup T]
    (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (w : ↥(closedForms n X)) (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v])
    (g : isometricFlowClosure Φ hi) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u,v] :=
  isometricFlowClosure.pullbackPairing_smul Φ hi hh w hp g e hz u v

assert_no_sorry LeanGeometry.isometricFlowClosure.pullbackPairing_smul

example {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I I ω (Φ t))
    (g : isometricFlowClosure Φ hi) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u,v] :=
  hw.pullbackPairing_eq_of_rotated_gradient_flow_closure f Φ hi hγ hsm hh g e hz u v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pullbackPairing_eq_of_rotated_gradient_flow_closure
end

-- The same compact closure acts holomorphically and preserves both f and ω.
example [TopologicalSpace X] [ChartedSpace V X] [IsManifold I ω X] [T3Space X]
    [PreconnectedSpace X] {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      CompactSpace (isometricFlowClosure Φ hi) ∧
      (∀ (g : isometricFlowClosure Φ hi) x, f (g • x) = f x) ∧
      (∀ g : isometricFlowClosure Φ hi, ContMDiff I I ω (fun x : X ↦ g • x)) ∧
      ∀ (g : isometricFlowClosure Φ hi) (e : Chart n X) z, z ∈ e.val.target →
        ∀ u v, pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u,v] := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ,hi,hsm,hγ,hh,hc,hf⟩ := hs.exists_isometric_rotated_gradient_flow
  exact ⟨Φ,hi,hγ,hc,hf,isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh,
    fun g e _ hz ↦ hs.positive.pullbackPairing_eq_of_rotated_gradient_flow_closure
      f Φ hi hγ hsm hh g e hz⟩
