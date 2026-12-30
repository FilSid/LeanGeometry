module

public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.ReflectingHyperplane
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Baire.Lemmas

/-! # Stabilizers on a finite linear slice

A faithful finite complex representation has an open dense free locus.
On a reflecting hyperplane the generic stabilizer is the pointwise fixing
subgroup of the whole hyperplane. Distinct elements with the same fixed
hyperplane thus contribute a single stabilizer order.
-/

public section
namespace LeanGeometry

open Set

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

/-- Use the given representation as the slice action, even when the scalars already
act by coordinatewise multiplication. -/
@[expose, instance_reducible] def linearSliceAction : MulAction H E where
  smul g z := ρ g z
  one_smul z := by change ρ 1 z = z; rw [map_one]; rfl
  mul_smul g h z := by change ρ (g * h) z = ρ g (ρ h z); rw [map_mul]; rfl

theorem continuousConstSMul_linearSliceAction :
    letI := linearSliceAction ρ
    ContinuousConstSMul H E := by
  let := linearSliceAction ρ
  exact ⟨fun g ↦ (ρ g).continuous⟩

theorem stabilizer_eq_of_linearSliceAction [MulAction H E]
    (hact : ∀ g : H, ∀ z : E, g • z = ρ g z) (z : E) :
    MulAction.stabilizer H z = (σ).stabilizer z := by
  ext g
  change g • z = z ↔ ρ g z = z
  rw [hact]

/-- Stabilizer fixing every vector of the given subspace. -/
@[expose] def linearFixingSubgroup (D : Submodule ℂ E) : Subgroup H :=
  ⨅ z : D, (σ).stabilizer z.val

@[simp] theorem mem_linearFixingSubgroup {D : Submodule ℂ E} {g : H} :
    g ∈ linearFixingSubgroup ρ D ↔ D ≤ (ρ g).toLinearMap.fixedSubmodule := by
  rw [linearFixingSubgroup, Subgroup.mem_iInf]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h z ↦ h z.property⟩

/-- The nonfree locus is the union of the fixed subspaces of nonidentity elements. -/
theorem nonfree_eq_iUnion_fixedSubmodule :
    {z | (σ).stabilizer z ≠ ⊥} =
      ⋃ g : {g : H // g ≠ 1}, ((ρ g.val).toLinearMap.fixedSubmodule : Set E) := by
  ext z
  rw [mem_ofPred_eq, Ne, Subgroup.eq_bot_iff_forall, mem_iUnion]
  push Not
  exact ⟨fun ⟨g, hg, hn⟩ ↦ ⟨⟨g, hn⟩, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg, g.property⟩⟩

/-- For a faithful representation each subspace in the nonfree locus is proper. -/
theorem fixedSubmodule_ne_top_of_injective (hi : Function.Injective ρ) {g : H}
    (hg : g ≠ 1) : (ρ g).toLinearMap.fixedSubmodule ≠ ⊤ := by
  intro h
  apply hg
  apply hi
  rw [map_one]
  exact ContinuousLinearMap.ext fun z ↦ LinearMap.congr_fun
    (LinearMap.fixedSubmodule_eq_top_iff.mp h) z

private theorem isOpen_dense_compl_iUnion_submodule {ι : Type*} [Finite ι]
    (A : ι → Submodule ℂ E) (hc : ∀ i, IsClosed (A i : Set E)) (hp : ∀ i, A i ≠ ⊤) :
    IsOpen (⋃ i, (A i : Set E))ᶜ ∧ Dense (⋃ i, (A i : Set E))ᶜ := by
  refine isClosed_isNowhereDense_iff_compl.mp
    ⟨isClosed_iUnion_of_finite hc, IsNowhereDense.iUnion fun i ↦ ?_⟩
  apply (hc i).isNowhereDense_iff.mpr
  exact not_nonempty_iff_eq_empty.mp fun h ↦ hp i ((A i).eq_top_of_nonempty_interior' h)

variable [Finite H]

/-- A faithful finite complex linear action is free on an open dense subset. -/
theorem isOpen_dense_free_linear (hi : Function.Injective ρ) :
    IsOpen {z | (σ).stabilizer z = ⊥} ∧
      Dense {z | (σ).stabilizer z = ⊥} := by
  have he : {z | (σ).stabilizer z = ⊥} =
      {z | (σ).stabilizer z ≠ ⊥}ᶜ := by ext; simp
  rw [he, nonfree_eq_iUnion_fixedSubmodule]
  exact isOpen_dense_compl_iUnion_submodule _
    (fun g ↦ isClosed_eq (ρ g.val).continuous continuous_id)
    (fun g ↦ fixedSubmodule_ne_top_of_injective ρ hi g.property)

variable (D : Submodule ℂ E)

omit [Finite H] in
/-- The points of `D` with exactly its pointwise stabilizer are obtained by
removing all fixed spaces not containing `D`. -/
theorem stabilizer_eq_linearFixingSubgroup_locus :
    {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D} =
      (⋃ g : {g : H // ¬ D ≤ (ρ g).toLinearMap.fixedSubmodule},
        (((ρ g.val).toLinearMap.fixedSubmodule.comap D.subtype) : Set D))ᶜ := by
  ext z
  rw [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
  constructor
  · rintro he ⟨g, hg⟩
    exact g.property ((mem_linearFixingSubgroup ρ).mp (he ▸
      (show g.val ∈ (σ).stabilizer z.val from hg)))
  · intro h
    apply le_antisymm
    · intro g hg
      rw [mem_linearFixingSubgroup]
      exact of_not_not fun hn ↦ h ⟨⟨g, hn⟩, hg⟩
    · exact iInf_le _ z

/-- Relative openness and density hold on any subspace, without requiring
the subspace to be invariant under the group. -/
theorem isOpen_dense_stabilizer_eq_linearFixingSubgroup :
    IsOpen {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D} ∧
      Dense {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D} := by
  rw [stabilizer_eq_linearFixingSubgroup_locus]
  refine isOpen_dense_compl_iUnion_submodule _
    (fun g ↦ isClosed_eq ((ρ g.val).continuous.comp continuous_subtype_val)
      continuous_subtype_val) ?_
  intro g ht
  exact g.property fun z hz ↦ Submodule.eq_top_iff'.mp ht ⟨z, hz⟩

/-- The generic stabilizer order of a reflecting hyperplane exceeds one. -/
theorem one_lt_card_linearFixingSubgroup (hD : D ∈ (σ).reflectingHyperplanes) :
    1 < Nat.card (linearFixingSubgroup ρ D) := by
  obtain ⟨g, hg, rfl⟩ := (σ).mem_reflectingHyperplanes.mp hD
  rw [Subgroup.one_lt_card_iff_ne_bot, Ne, Subgroup.eq_bot_iff_forall]
  exact fun h ↦ (σ).ne_one_of_finrank_quotient_fixedSubmodule_eq_one hg
    (h g ((mem_linearFixingSubgroup ρ).mpr le_rfl))

/-- Bounds for the rational coefficient of a local branch component in
Sun–Zhang (3.3). -/
theorem linearFixingSubgroup_coeff_mem_Ioo (hD : D ∈ (σ).reflectingHyperplanes) :
    1 - 1 / (Nat.card (linearFixingSubgroup ρ D) : ℚ) ∈ Ioo 0 1 := by
  have h : (1 : ℚ) < Nat.card (linearFixingSubgroup ρ D) := by
    exact_mod_cast one_lt_card_linearFixingSubgroup ρ D hD
  have hp := zero_lt_one.trans h
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr (by rw [one_mul]; exact h)),
    sub_lt_self _ (div_pos zero_lt_one hp)⟩

section Slice
variable {G X : Type*} [Group G] [MulAction G X] {K : Subgroup G} [Finite K]
    [MulAction K E] (τ : ContRepresentation ℂ K E)

/-- On any slice on which stabilizers agree, the ambient generic stabilizer on a
subspace is the embedded pointwise stabilizer, of the same order. -/
theorem exists_open_dense_stabilizer_slice
    (hact : ∀ g : K, ∀ z : E, g • z = τ g z)
    {s : E → X} {U : Set E}
    (hs : ∀ z ∈ U, MulAction.stabilizer G (s z) = (MulAction.stabilizer K z).map K.subtype)
    (L : Submodule ℂ E) :
    ∃ W : Set L, IsOpen W ∧ Dense W ∧ ∀ z ∈ W, z.val ∈ U →
      MulAction.stabilizer G (s z.val) = (linearFixingSubgroup τ L).map K.subtype ∧
      Nat.card (MulAction.stabilizer G (s z.val)) = Nat.card (linearFixingSubgroup τ L) := by
  obtain ⟨ho, hd⟩ := isOpen_dense_stabilizer_eq_linearFixingSubgroup τ L
  refine ⟨_, ho, hd, ?_⟩
  intro z hz hu
  rw [hs z.val hu, stabilizer_eq_of_linearSliceAction τ hact, mem_ofPred.mp hz]
  exact ⟨rfl, Subgroup.card_map_of_injective K.subtype_injective⟩

end Slice
end LeanGeometry
