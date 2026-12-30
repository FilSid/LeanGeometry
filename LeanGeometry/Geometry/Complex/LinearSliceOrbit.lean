module

public import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
public import Mathlib.Topology.Algebra.MulAction

/-! # Generic stabilizers on images of linear slices

An abelian action has an unambiguous stabilizer at any point of the orbit space.
On the image of a subspace of a finite linear slice the generic stabilizer is the
embedded pointwise stabilizer. The topology on the image is the relative topology.
-/

public section
namespace LeanGeometry

open Set MulAction

variable {G X : Type*} [CommGroup G] [MulAction G X]

/-- Stabilizer of any representative of an orbit of a commutative group. -/
@[expose] def orbitStabilizer : orbitRel.Quotient G X → Subgroup G :=
  Quotient.lift (stabilizer G) fun x y h ↦ by
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    ext a
    rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_comm a g]
    exact (MulAction.injective g).eq_iff

@[simp] theorem orbitStabilizer_mk (x : X) :
    orbitStabilizer (Quotient.mk (orbitRel G X) x) = stabilizer G x := rfl

variable {H : Subgroup G} [Finite H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

private theorem isOpen_linear_stabilizer_le (K : Subgroup H) :
    IsOpen {z | (σ).stabilizer z ≤ K} := by
  have he : {z | (σ).stabilizer z ≤ K} =
      ⋂ g : {g : H // g ∉ K}, {z : E | ρ g.val z ≠ z} := by
    ext z
    rw [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h g hg ↦ g.property (h hg), fun h g hg ↦
      of_not_not fun hn ↦ h ⟨g, hn⟩ hg⟩
  rw [he]
  exact isOpen_iInter_of_finite fun g ↦
    (isClosed_eq (ρ g.val).continuous continuous_id).isOpen_compl

variable [TopologicalSpace X] {U : Set E} {p : E → orbitRel.Quotient G X}
    (hu : IsOpen U) (hc : ContinuousOn p U) (ho : IsOpenMap (U.domRestrict p))
    (hs : ∀ z ∈ U, orbitStabilizer (p z) =
      ((ContRepresentation.toRepresentation ℂ H E ρ).stabilizer z).map H.subtype)

include ho hs in
/-- In a finite slice, the condition that the stabilizer lie in a given subgroup
is open on the orbit space. -/
theorem isOpen_image_inter_orbitStabilizer_le (K : Subgroup G) :
    IsOpen (p '' U ∩ {q | orbitStabilizer q ≤ K}) := by
  let S := {z : E | (σ).stabilizer z ≤ K.comap H.subtype}
  have he : p '' U ∩ {q | orbitStabilizer q ≤ K} =
      U.domRestrict p '' (Subtype.val ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hq⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      exact Subgroup.map_le_iff_le_comap.mp ((hs z hz).symm ▸ (mem_ofPred.mp hq))
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨_, z.property, rfl⟩, ?_⟩
      change orbitStabilizer (p z.val) ≤ K
      rw [hs _ z.property, Subgroup.map_le_iff_le_comap]
      exact hz
  rw [he]
  exact ho _ ((isOpen_linear_stabilizer_le ρ _).preimage continuous_subtype_val)

include hu hc ho hs in
/-- On the image of any subspace, the stabilizer equals its pointwise stabilizer
on a relatively open dense set. In particular this applies to reflecting hyperplanes. -/
theorem isOpen_dense_orbitStabilizer_eq_linearFixingSubgroup (D : Submodule ℂ E) :
    IsOpen {q : ↥(p '' (U ∩ (D : Set E))) |
      orbitStabilizer q.val = (linearFixingSubgroup ρ D).map H.subtype} ∧
    Dense {q : ↥(p '' (U ∩ (D : Set E))) |
      orbitStabilizer q.val = (linearFixingSubgroup ρ D).map H.subtype} := by
  let K := (linearFixingSubgroup ρ D).map H.subtype
  constructor
  · refine isOpen_induced_iff.mpr ⟨_, isOpen_image_inter_orbitStabilizer_le ρ ho hs K, ?_⟩
    ext q
    obtain ⟨q, z, ⟨hz, hd⟩, rfl⟩ := q
    have hle : K ≤ orbitStabilizer (p z) := by
      rw [hs _ hz]
      exact Subgroup.map_mono (iInf_le _ (⟨z, hd⟩ : D))
    exact ⟨fun h ↦ le_antisymm h.2 hle, fun h ↦ ⟨⟨z, hz, rfl⟩, le_of_eq h⟩⟩
  · apply dense_iff_inter_open.mpr
    intro B hB hne
    obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hB
    obtain ⟨⟨_, z, ⟨hz, hd⟩, rfl⟩, hvz⟩ := hne
    obtain ⟨w, ⟨hw, hvw⟩, he⟩ :=
      (isOpen_dense_stabilizer_eq_linearFixingSubgroup ρ D).2.inter_open_nonempty _
        ((hc.isOpen_inter_preimage hu hv).preimage continuous_subtype_val)
        ⟨(⟨z, hd⟩ : D), hz, hvz⟩
    refine ⟨⟨_, w.val, ⟨hw, w.property⟩, rfl⟩, hvw, ?_⟩
    change orbitStabilizer (p w.val) = _
    rw [hs _ hw, mem_ofPred.mp he]

include hu hc hs in
/-- Every orbit in a faithful linear slice is a limit of free orbits. -/
theorem image_subset_closure_free_orbits (hi : Function.Injective ρ) :
    p '' U ⊆ closure {q | orbitStabilizer q = ⊥} := by
  rintro _ ⟨z, hz, rfl⟩
  apply mem_closure_iff.mpr
  intro V hv hzv
  obtain ⟨w, ⟨hw, hvw⟩, he⟩ := (isOpen_dense_free_linear ρ hi).2.inter_open_nonempty _
    (hc.isOpen_inter_preimage hu hv) ⟨z, hz, hzv⟩
  refine ⟨p w, hvw, ?_⟩
  rw [mem_ofPred_eq, hs _ hw, mem_ofPred.mp he, Subgroup.map_bot]

/-- If the same nonempty branch is described by two slices, its generic
stabilizer is independent of the description. -/
theorem eq_of_isOpen_dense_orbitStabilizer {B : Set (orbitRel.Quotient G X)}
    (hne : B.Nonempty) {K L : Subgroup G}
    (hoK : IsOpen {q : B | orbitStabilizer q.val = K})
    (hdK : Dense {q : B | orbitStabilizer q.val = K})
    (hdL : Dense {q : B | orbitStabilizer q.val = L}) : K = L := by
  let ⟨q, hq⟩ := hne
  let : Nonempty B := ⟨⟨q, hq⟩⟩
  obtain ⟨_, hk, hl⟩ := hdL.inter_open_nonempty _ hoK hdK.nonempty
  exact (mem_ofPred.mp hk).symm.trans (mem_ofPred.mp hl)

end LeanGeometry
