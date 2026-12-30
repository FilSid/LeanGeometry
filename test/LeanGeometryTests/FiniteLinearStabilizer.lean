module

import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
import LeanGeometry.Topology.OrbitQuotientSlice
import Mathlib.Analysis.Complex.Circle
import Mathlib.Util.AssertNoSorry

open LeanGeometry Set Filter MulAction
open scoped Topology

variable {m : ℕ} {H : Subgroup Circle} [Finite H]
local notation "E" => (Fin m → ℂ)
variable (ρ : ContRepresentation ℂ H (Fin m → ℂ))
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

example (z : E) :
    letI := linearSliceAction ρ
    letI : SMul H E := (linearSliceAction ρ).toSMul
    stabilizer H z = (σ).stabilizer z := by
  let A : MulAction H E := linearSliceAction ρ
  let : SMul H E := A.toSMul
  exact stabilizer_eq_of_linearSliceAction ρ (fun _ _ ↦ rfl) z

example (hi : Function.Injective ρ) :
    {z | (σ).stabilizer z ≠ ⊥} =
      ⋃ g : {g : H // g ≠ 1}, ((ρ g.val).toLinearMap.fixedSubmodule : Set E) ∧
    (∀ g : H, g ≠ 1 → (ρ g).toLinearMap.fixedSubmodule ≠ ⊤) ∧
    IsOpen {z | (σ).stabilizer z = ⊥} ∧ Dense {z | (σ).stabilizer z = ⊥} :=
  ⟨nonfree_eq_iUnion_fixedSubmodule ρ,
    fun _ hg ↦ fixedSubmodule_ne_top_of_injective ρ hi hg, isOpen_dense_free_linear ρ hi⟩

example (D : Submodule ℂ E) (hD : D ∈ (σ).reflectingHyperplanes) :
    Module.finrank ℂ (E ⧸ D) = 1 ∧
    (∀ g : H, g ∈ linearFixingSubgroup ρ D ↔ D ≤ (ρ g).toLinearMap.fixedSubmodule) ∧
    {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D} =
      (⋃ g : {g : H // ¬ D ≤ (ρ g).toLinearMap.fixedSubmodule},
        (((ρ g.val).toLinearMap.fixedSubmodule.comap D.subtype) : Set D))ᶜ ∧
    IsOpen {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D} ∧
    Dense {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D} :=
  ⟨(σ).finrank_quotient_of_mem_reflectingHyperplanes hD, fun _ ↦ mem_linearFixingSubgroup ρ,
    stabilizer_eq_linearFixingSubgroup_locus ρ D,
    isOpen_dense_stabilizer_eq_linearFixingSubgroup ρ D⟩

-- The order in (3.3) is the order for the original circle action. Every
-- neighborhood of the slice origin contains a point attaining this order.
example {X : Type*} [TopologicalSpace X] [MulAction Circle X] [ProperSMul Circle X]
    (s : E → X) (hH : H = stabilizer Circle (s 0))
    (heq : ∀ᶠ z in 𝓝 (0 : E), ∀ h : H, s (ρ h z) = h.val • s z)
    (hloc : IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • s p.2) {(1, 0)})
    (D : Submodule ℂ E) (hD : D ∈ (σ).reflectingHyperplanes)
    (B : Set E) (hB : B ∈ 𝓝 (0 : E)) :
    ∃ z : D, z.val ∈ B ∧ stabilizer Circle (s z.val) = (linearFixingSubgroup ρ D).map H.subtype ∧
      1 < Nat.card (stabilizer Circle (s z.val)) ∧
      1 - 1 / (Nat.card (stabilizer Circle (s z.val)) : ℚ) ∈ Ioo 0 1 := by
  let A : MulAction H E := linearSliceAction ρ
  let : SMul H E := A.toSMul
  let hc : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction ρ
  have hfix : ∀ h : H, h • (0 : E) = 0 := fun h ↦ (ρ h).map_zero
  obtain ⟨U, ho, hu, hb, -, -, hs, -⟩ :=
    exists_orbitQuotientSlice H s 0 hH hfix heq hloc hB
  obtain ⟨W, -, hd, hw⟩ := exists_open_dense_stabilizer_slice ρ (fun _ _ ↦ rfl) hs D
  obtain ⟨z, hz, hzw⟩ := hd.inter_open_nonempty _ (ho.preimage continuous_subtype_val)
    ⟨(0 : D), hu⟩
  obtain ⟨he, hc⟩ := hw z hzw hz
  refine ⟨z, hb hz, he, ?_⟩
  rw [hc]
  exact ⟨one_lt_card_linearFixingSubgroup ρ D hD, linearFixingSubgroup_coeff_mem_Ioo ρ D hD⟩

assert_no_sorry LeanGeometry.linearSliceAction
assert_no_sorry LeanGeometry.continuousConstSMul_linearSliceAction
assert_no_sorry LeanGeometry.stabilizer_eq_of_linearSliceAction
assert_no_sorry LeanGeometry.linearFixingSubgroup
assert_no_sorry LeanGeometry.mem_linearFixingSubgroup
assert_no_sorry LeanGeometry.nonfree_eq_iUnion_fixedSubmodule
assert_no_sorry LeanGeometry.fixedSubmodule_ne_top_of_injective
assert_no_sorry LeanGeometry.isOpen_dense_free_linear
assert_no_sorry LeanGeometry.stabilizer_eq_linearFixingSubgroup_locus
assert_no_sorry LeanGeometry.isOpen_dense_stabilizer_eq_linearFixingSubgroup
assert_no_sorry LeanGeometry.one_lt_card_linearFixingSubgroup
assert_no_sorry LeanGeometry.linearFixingSubgroup_coeff_mem_Ioo
assert_no_sorry LeanGeometry.exists_open_dense_stabilizer_slice
