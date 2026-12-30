module

import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosureVariation
import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosure
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

section
variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (Φ : Flow ℝ X)
    (hf : ∀ t x, f (Φ t x) = f x) (η : Chart n X → V → V)
    (hv : ∀ (x : X) (t : ℝ) (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val (Φ t x))) t)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
    fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0 :=
  fderiv_eq_zero_of_invariant_flow f Φ hf η hv e z hz

assert_no_sorry LeanGeometry.Kahler.fderiv_eq_zero_of_invariant_flow

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I I ω (Φ t))
    (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v])
    (η : Chart n X → V → V) (hη : ∀ e z, z ∈ e.val.target → DifferentiableAt ℝ (η e) z)
    (hv : ∀ (x : X) (t : ℝ) (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val (Φ t x))) t)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (u v : V) :
    (0 : ℝ) = fderiv ℝ (w.val e) z (η e z) ![u,v] +
      w.val e z ![fderiv ℝ (η e) z u,v] + w.val e z ![u,fderiv ℝ (η e) z v] :=
  infinitesimal_pairing_of_flow w Φ hsm hh hp η hη hv e z hz u v

assert_no_sorry LeanGeometry.Kahler.infinitesimal_pairing_of_flow
end

-- A second flow in the closure need not coincide with the rotated gradient flow.
example [EMetricSpace X] [ChartedSpace V X] [IsManifold I ω X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I I ω (Φ t))
    (Ψ : Flow ℝ X) (hΨ : ∀ t, ∃ g : isometricFlowClosure Φ hi, Ψ t = (fun x : X ↦ g • x))
    (hreg : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Ψ))
    (η : Chart n X → V → V) (hη : IsSmoothChartField η)
    (hv : ∀ (x : X) (t : ℝ) (e : Chart n X), Ψ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Ψ s x)) (η e (e.val (Ψ t x))) t) :
    (∀ e z, z ∈ e.val.target → fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0) ∧
    ∀ e z, z ∈ e.val.target → ∀ u v,
      (0 : ℝ) = fderiv ℝ (w.val e) z (η e z) ![u,v] +
        w.val e z ![fderiv ℝ (η e) z u,v] + w.val e z ![u,fderiv ℝ (η e) z v] := by
  have hf (t : ℝ) (x : X) : f (Φ t x) = f x := by
    simpa only [Φ.map_zero_apply] using (hγ x).potential_eq t 0
  refine ⟨fderiv_eq_zero_of_invariant_flow f Ψ ?_ η hv,
    infinitesimal_pairing_of_flow w Ψ hreg ?_ ?_ η
      (fun e z hz ↦ (hη.smooth e z hz).differentiableAt (by simp)) hv⟩
  · intro t x
    obtain ⟨g, hg⟩ := hΨ t
    rw [hg]
    exact isometricFlowClosure.invariant Φ hi f.contMDiff.continuous hf g x
  · intro t
    obtain ⟨g, hg⟩ := hΨ t
    rw [hg]
    exact isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh g
  · intro t e z hz
    obtain ⟨g, hg⟩ := hΨ t
    rw [hg]
    exact hw.pullbackPairing_eq_of_rotated_gradient_flow_closure f Φ hi hγ hsm hh g e hz
