module

public import LeanGeometry.Bridges.Kahler.ShrinkerMomentGenerator
public import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosure
import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosureVariation
import LeanGeometry.Bridges.Kahler.HolomorphicFlowGenerator

/-! # Hamiltonians for the flows in the isometric closure

Each continuous real flow in the closure of the soliton's rotated gradient
flow has a unique normalized Hamiltonian. The generator at time zero
already determines this function. No regularity in the flow parameter
is required as additional input.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

section Flow

variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- For a flow it suffices to verify the Hamiltonian velocity at time
zero at every point in every chart. -/
theorem IsPositiveForm.rotatedGradientCurveOn_flow_iff_zero (hw : IsPositiveForm w)
    (u : FunR) (Φ : Flow ℝ X) :
    (∀ x, hw.IsRotatedGradientCurveOn u (fun t ↦ Φ t x) univ) ↔
    ∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivAt (fun t ↦ e.val (Φ t (e.val.symm z))) (Complex.I • hw.chartGradient u e z) 0 := by
  constructor
  · intro h e z hz
    have hx : Φ 0 (e.val.symm z) ∈ e.val.source := by
      rw [Φ.map_zero_apply]
      exact e.val.map_target hz
    simpa only [Function.comp_def, Φ.map_zero_apply, e.val.right_inv hz] using
      (h _ 0 trivial).2 e hx
  · intro h x t _
    have hc : Continuous (fun s ↦ Φ s x) := Φ.continuous continuous_id continuous_const
    refine ⟨hc.continuousAt, fun e he ↦ ?_⟩
    have hd := h e _ (e.val.map_source he)
    rw [e.val.left_inv he] at hd
    have hd₀ : HasDerivAt (fun s ↦ e.val (Φ s (Φ t x)))
        (Complex.I • hw.chartGradient u e (e.val (Φ t x))) (t - t) := by
      rw [sub_self]
      exact hd
    simpa only [Function.comp_def, ← Φ.map_add, sub_add_cancel] using
      HasDerivAt.comp_sub_const t t (f := fun s ↦ e.val (Φ s (Φ t x))) hd₀

variable [T3Space X]

/-- A holomorphic flow preserving f and ω has a unique normalized Hamiltonian. -/
theorem IsKahlerRicciShrinker.existsUnique_moment_of_flow (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) (hf : ∀ t x, f (Φ t x) = f x)
    (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v]) :
    ∃! u : FunR, (∀ x, hs.positive.IsRotatedGradientCurveOn u (fun t ↦ Φ t x) univ) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 := by
  obtain ⟨η, hη, hhol, hv⟩ := exists_holomorphic_flow_generator Φ hh
  have hi := fderiv_eq_zero_of_invariant_flow f Φ hf η hv
  have hk := infinitesimal_pairing_of_flow w Φ (contMDiff_of_holomorphic_flow Φ hh) hh hp η
    (fun e z hz ↦ (hη.smooth e z hz).differentiableAt (by simp)) hv
  obtain ⟨u, ⟨hg, hm⟩, hu⟩ := hs.existsUnique_moment_of_generator hη hhol hi hk
  have hvel (e : Chart n X) z (hz : z ∈ e.val.target) :
      HasDerivAt (fun t ↦ e.val (Φ t (e.val.symm z))) (η e z) 0 := by
    have hx : Φ 0 (e.val.symm z) ∈ e.val.source := by
      rw [Φ.map_zero_apply]
      exact e.val.map_target hz
    simpa only [Φ.map_zero_apply, e.val.right_inv hz] using hv _ 0 e hx
  refine ⟨u, ⟨(hs.positive.rotatedGradientCurveOn_flow_iff_zero u Φ).mpr ?_, hm⟩, ?_⟩
  · intro e z hz
    rw [← hg e z hz]
    exact hvel e z hz
  · rintro v ⟨hc, hv'⟩
    refine hu v ⟨?_, hv'⟩
    exact fun e z hz ↦ (hvel e z hz).unique
      ((hs.positive.rotatedGradientCurveOn_flow_iff_zero v Φ).mp hc e z hz)

/-- The time-zero formulation of the normalized moment equation, for
use with infinitesimal generators of a group action. -/
theorem IsKahlerRicciShrinker.existsUnique_moment_of_flow_zero (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) (hf : ∀ t x, f (Φ t x) = f x)
    (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v]) :
    ∃! u : FunR, (∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivAt (fun t ↦ e.val (Φ t (e.val.symm z))) (Complex.I • hs.positive.chartGradient u e z) 0) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 := by
  simp_rw [← hs.positive.rotatedGradientCurveOn_flow_iff_zero]
  exact hs.existsUnique_moment_of_flow Φ hh hf hp

end Flow

variable [EMetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- Every real flow in the isometric closure has its own normalized
Hamiltonian, even when it is not the original rotated gradient flow. -/
theorem IsKahlerRicciShrinker.existsUnique_moment_of_closure_flow
    (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ∀ t, ContMDiff I I ω (Φ t)) (Ψ : Flow ℝ X)
    (hΨ : ∀ t, ∃ g : isometricFlowClosure Φ hi, Ψ t = (fun x : X ↦ g • x)) :
    ∃! u : FunR, (∀ x, hs.positive.IsRotatedGradientCurveOn u (fun t ↦ Ψ t x) univ) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 := by
  have hf (t : ℝ) (x : X) : f (Φ t x) = f x := by
    simpa only [Φ.map_zero_apply] using (hγ x).potential_eq t 0
  apply hs.existsUnique_moment_of_flow Ψ
  · intro t
    obtain ⟨g, hg⟩ := hΨ t
    rw [hg]
    exact isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh g
  · intro t x
    obtain ⟨g, hg⟩ := hΨ t
    rw [hg]
    exact isometricFlowClosure.invariant Φ hi f.contMDiff.continuous hf g x
  · intro t e z hz
    obtain ⟨g, hg⟩ := hΨ t
    rw [hg]
    exact hs.positive.pullbackPairing_eq_of_rotated_gradient_flow_closure f Φ hi hγ
      (contMDiff_of_holomorphic_flow Φ hh) hh g e hz

end LeanGeometry.Kahler
