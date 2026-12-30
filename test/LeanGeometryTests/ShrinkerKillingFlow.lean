module

import LeanGeometry.Bridges.Kahler.ShrinkerKillingFlow
import LeanGeometry.Geometry.Kahler.HolomorphicSmallSubgroup
import Mathlib.Util.AssertNoSorry

/-! Check both complete flows and the action of the very same compact closure. -/

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

example [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ t, ContMDiff I I ω (Φ t) :=
  hs.exists_holomorphic_gradient_flow

example [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t, ContMDiff I I ω (Φ t)) ∧ CompactSpace (isometricFlowClosure Φ hi) ∧
      ∀ (g : isometricFlowClosure Φ hi) x, f (g • x) = f x :=
  hs.exists_isometric_rotated_gradient_flow

example [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      CompactSpace (isometricFlowClosure Φ hi) ∧
      (∀ (g : isometricFlowClosure Φ hi) x, f (g • x) = f x) ∧
      (∀ g : isometricFlowClosure Φ hi, ContMDiff I I ω (fun x : X ↦ g • x)) ∧
      ∃ U ∈ 𝓝 (1 : isometricFlowClosure Φ hi),
        ∀ H : Subgroup (isometricFlowClosure Φ hi), (H : Set _) ⊆ U → H = ⊥ := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ,hi,_,hγ,hh,hc,he⟩ := hs.exists_isometric_rotated_gradient_flow
  exact ⟨Φ,hi,hγ,hc,he,isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh,
    isometricFlowClosure.no_small_subgroups (n := n) Φ hi hh⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_holomorphic_gradient_flow
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_isometric_rotated_gradient_flow
