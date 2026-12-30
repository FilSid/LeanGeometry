module

import LeanGeometry.Geometry.Kahler.HolomorphicSmallSubgroup
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Util.AssertNoSorry

/-! Test the holomorphic action criterion and the compact closure of a real flow. -/

open LeanGeometry LeanGeometry.Kahler
open scoped ContDiff Manifold Topology

section Action

variable {G E X : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] [T2Space X]
    [ConnectedSpace X] [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]

example (hh : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun x : X ↦ g • x)) :
    ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ :=
  no_small_subgroups_of_holomorphic hh

end Action

section Flow

variable {n : ℕ} {T X : Type*} [TopologicalSpace T] [AddGroup T] [EMetricSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "I" => 𝓘(ℂ, Fin n → ℂ)

example (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (g : isometricFlowClosure Φ hi) : ContMDiff I I ω (fun x : X ↦ g • x) :=
  isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh g

example [ConnectedSpace X] (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t))
    (hh : ∀ t, ContMDiff I I ω (Φ t)) :
    ∃ U ∈ 𝓝 (1 : isometricFlowClosure Φ hi),
      ∀ H : Subgroup (isometricFlowClosure Φ hi), (H : Set _) ⊆ U → H = ⊥ :=
  isometricFlowClosure.no_small_subgroups (n := n) Φ hi hh

example [ConnectedSpace X] (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hh : ∀ t, ContMDiff I I ω (Φ t)) {f : X → ℝ} (hp : IsProperMap f)
    (hf : ∀ t x, f (Φ t x) = f x) :
    CompactSpace (isometricFlowClosure Φ hi) ∧ ConnectedSpace (isometricFlowClosure Φ hi) ∧
    IsMulCommutative (isometricFlowClosure Φ hi) ∧
    (∀ g : isometricFlowClosure Φ hi, ContMDiff I I ω (fun x : X ↦ g • x) ∧
      ∀ x : X, f (g • x) = f x) ∧
    ∃ U ∈ 𝓝 (1 : isometricFlowClosure Φ hi),
      ∀ H : Subgroup (isometricFlowClosure Φ hi), (H : Set _) ⊆ U → H = ⊥ :=
  ⟨isometricFlowClosure.compactSpace_of_isCompact_fiber Φ hi
      (fun _ ↦ hp.isCompact_preimage isCompact_singleton) hf,
    inferInstance, inferInstance,
    fun g ↦ ⟨isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh g,
      isometricFlowClosure.invariant Φ hi hp.continuous hf g⟩,
    isometricFlowClosure.no_small_subgroups (n := n) Φ hi hh⟩

end Flow

assert_no_sorry LeanGeometry.Kahler.no_small_subgroups_of_holomorphic
assert_no_sorry LeanGeometry.isometricFlowClosure.contMDiff_smul
assert_no_sorry LeanGeometry.isometricFlowClosure.no_small_subgroups
