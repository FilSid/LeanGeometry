module

import LeanGeometry.Geometry.Kahler.HolomorphicFlowGeneratorLocal
import LeanGeometry.Bridges.Kahler.HolomorphicFlowGenerator
import LeanGeometry.Geometry.Kahler.HolomorphicSmallSubgroup
import Mathlib.Util.AssertNoSorry

/-! Test the local calculation, the global field, and real one-parameter
subgroups of the closure acting on the given complex manifold. -/

open LeanGeometry LeanGeometry.Kahler KAWA Set Filter
open scoped Manifold ContDiff Topology

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {U : Set E} {A : Set ℝ} {F : ℝ → E → E}
    (hA : IsOpen A) (ha : OrdConnected A) (h0 : (0 : ℝ) ∈ A) (hU : IsOpen U)
    (hc : ∀ t ∈ A, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (t,y))
    (hd : ∀ t ∈ A, DifferentiableOn ℂ (F t) U)
    (hz : ∀ y ∈ U, F 0 y = y)
    (hadd : ∀ y ∈ U, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ A, F t (F s y) = F (t + s) y)
    {z : E} (hzu : z ∈ U) :
    ContDiffAt ℂ ω (fun y ↦ deriv (fun s ↦ F s y) 0) z ∧
      HasDerivAt (fun s ↦ F s z) (deriv (fun s ↦ F s z) 0) 0 :=
  holomorphic_generator_of_local_flow hA ha h0 hU hc hd hz hadd hzu

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

section Flow

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) :
    ∃ η : Chart n X → V → V, IsSmoothChartField η ∧
      (∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z) ∧
      ∀ (x : X) (t : ℝ) (e : Chart n X), Φ t x ∈ e.val.source →
        HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val (Φ t x))) t :=
  exists_holomorphic_flow_generator Φ hh

example [T2Space X] (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) :=
  contMDiff_of_holomorphic_flow Φ hh

end Flow

example {X : Type*} [EMetricSpace X] [ChartedSpace V X] [IsManifold I ω X]
    (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (ρ : Multiplicative ℝ →* isometricFlowClosure Φ hi) (hρ : Continuous ρ) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × X ↦ ρ (Multiplicative.ofAdd p.1) • p.2) ∧
      ∃ η : Chart n X → V → V, IsSmoothChartField η ∧
        (∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z) ∧
        ∀ (x : X) (e : Chart n X), x ∈ e.val.source →
          HasDerivAt (fun s ↦ e.val (ρ (Multiplicative.ofAdd s) • x)) (η e (e.val x)) 0 := by
  let Ψ : Flow ℝ X := {
    toFun := fun t x ↦ ρ (Multiplicative.ofAdd t) • x
    cont' := (hρ.comp (continuous_ofAdd.comp continuous_fst)).smul continuous_snd
    map_zero' := fun x ↦ by simp
    map_add' := fun t s x ↦ by rw [ofAdd_add, map_mul, mul_smul] }
  have hΨ (t : ℝ) : ContMDiff I I ω (Ψ t) :=
    isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh (ρ (Multiplicative.ofAdd t))
  obtain ⟨η,hη,ha,hd⟩ := exists_holomorphic_flow_generator Ψ hΨ
  refine ⟨contMDiff_of_holomorphic_flow Ψ hΨ,η,hη,ha,fun x e he ↦ ?_⟩
  have h := hd x 0 e (by rwa [Ψ.map_zero_apply])
  rw [Ψ.map_zero_apply] at h
  exact h

assert_no_sorry LeanGeometry.Kahler.holomorphic_generator_of_local_flow
assert_no_sorry LeanGeometry.Kahler.exists_holomorphic_flow_generator
assert_no_sorry LeanGeometry.Kahler.contMDiff_of_holomorphic_flow
