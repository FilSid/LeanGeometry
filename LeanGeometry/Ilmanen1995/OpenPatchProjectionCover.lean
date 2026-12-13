module

public import LeanGeometry.Ilmanen1995.CompactProjectionSheets
public import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-! # The actual open material patch gives a proper finite covering
away from the image of its frontier. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

variable {M P : Type*} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace P] [T2Space P]

/-- The compact closure is used solely to prove properness. Removing the
image of the frontier identifies its restricted source with the actual
open material patch. Empty fibers are allowed in the covering statement. -/
public theorem proper_and_finite_covering_of_open_patch_avoids_frontier
    {g : M → P} (hg : Continuous g) {Q : Set M} (hQ : IsOpen Q)
    (hK : IsCompact (closure Q)) {B : Set P} (hB : IsOpen B)
    (hAvoid : Disjoint (g '' frontier Q) B) (hLocal : IsLocalHomeomorphOn g Q) :
    IsProperMap (B.restrictPreimage (Q.domRestrict g)) ∧
      IsCoveringMapOn (Q.domRestrict g) B ∧
      ∀ y ∈ B, ((Q.domRestrict g) ⁻¹' {y}).Finite := by
  let K := closure Q
  have hInside {x : M} (hx : x ∈ K) (hy : g x ∈ B) : x ∈ Q := by
    by_contra hOut
    have hFr : x ∈ frontier Q := ⟨hx,fun hi ↦ hOut (interior_subset hi)⟩
    exact disjoint_left.mp hAvoid (mem_image_of_mem _ hFr) hy
  have hInterior : K ∩ g ⁻¹' B ⊆ interior K := by
    intro x hx
    exact (interior_maximal subset_closure hQ) (hInside hx.1 hx.2)
  have hLocalK : IsLocalHomeomorphOn g (K ∩ g ⁻¹' B) :=
    hLocal.mono fun _ hx ↦ hInside hx.1 hx.2
  have hCovK := isCoveringMapOn_domRestrict_of_compact hg hK hInterior hLocalK
  let AK := (K.domRestrict g) ⁻¹' B
  let AQ := (Q.domRestrict g) ⁻¹' B
  let e : AQ ≃ₜ AK :=
    { toFun := fun x ↦ ⟨⟨x.val.val, subset_closure x.val.property⟩,x.property⟩
      invFun := fun x ↦ ⟨⟨x.val.val,hInside x.val.property x.property⟩,x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hGK : Continuous (K.domRestrict g) := hg.comp continuous_subtype_val
  have hProper : IsProperMap (B.restrictPreimage (Q.domRestrict g)) :=
    ((hGK.isProperMap.restrictPreimage B).comp e.isProperMap)
  have hCovR : IsCoveringMap (B.restrictPreimage (Q.domRestrict g)) :=
    hCovK.isCoveringMap_restrictPreimage.comp_homeomorph e
  have hCov : IsCoveringMapOn (Q.domRestrict g) B :=
    IsCoveringMapOn.of_isCoveringMap_restrictPreimage B hB
      (hB.preimage (hg.comp continuous_subtype_val)) hCovR
  refine ⟨hProper,hCov,fun y hy ↦ ?_⟩
  let _ : DiscreteTopology ↥((K.domRestrict g) ⁻¹' {y}) := (hCovK y hy).discreteTopology_fiber
  let _ : CompactSpace ↥((K.domRestrict g) ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp ((isClosed_singleton.preimage hGK).isCompact)
  let _ : Finite ↥((K.domRestrict g) ⁻¹' {y}) :=
    finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let lift (x : ↥((Q.domRestrict g) ⁻¹' {y})) : ↥((K.domRestrict g) ⁻¹' {y}) :=
    ⟨⟨x.val.val,subset_closure x.val.property⟩,x.property⟩
  have hLift : Injective lift := fun x z heq ↦
    Subtype.ext (Subtype.ext (congrArg (fun w ↦ w.val.val) heq))
  let _ : Finite ↥((Q.domRestrict g) ⁻¹' {y}) := Finite.of_injective lift hLift
  exact Set.toFinite _

omit [T2Space M] [T2Space P] in

/-- Natural sheet count is constant on every nonempty preconnected region
of a base covered by the actual open patch. It is positive precisely when
a material point of the patch projects into the region. -/
public theorem exists_const_card_open_patch_fiber_of_covering
    {g : M → P} {Q : Set M} {B D : Set P}
    (hCover : IsCoveringMapOn (Q.domRestrict g) B)
    (hFinite : ∀ y ∈ B, ((Q.domRestrict g) ⁻¹' {y}).Finite)
    (hDB : D ⊆ B) (hD : IsPreconnected D) (hne : D.Nonempty) :
    ∃ n : ℕ,
      (∀ y ∈ D, (Q ∩ g ⁻¹' {y}).Finite ∧ Nat.card ↥(Q ∩ g ⁻¹' {y}) = n) ∧
      (0 < n ↔ ∃ x ∈ Q, g x ∈ D) ∧
      (0 < n → D ⊆ g '' Q) := by
  obtain ⟨y₀,hy₀⟩ := hne
  let gQ := Q.domRestrict g
  let n := Nat.card ↥(gQ ⁻¹' {y₀})
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  have hCount (y : P) (hy : y ∈ D) : Nat.card ↥(gQ ⁻¹' {y}) = n :=
    (isLocallyConstant_card_fiber_of_isCoveringMapOn
       (fun z hz ↦ hCover z (hDB hz) : IsCoveringMapOn gQ D)).apply_eq_of_preconnectedSpace
        ⟨y,hy⟩ ⟨y₀,hy₀⟩
  have hFib (y : P) (hy : y ∈ D) : (Q ∩ g ⁻¹' {y}).Finite ∧ Nat.card ↥(Q ∩ g ⁻¹' {y}) = n := by
    let e : ↥(Q ∩ g ⁻¹' {y}) ≃ ↥(gQ ⁻¹' {y}) :=
      { toFun := fun x ↦ ⟨⟨x.val,x.property.1⟩,x.property.2⟩
        invFun := fun x ↦ ⟨x.val.val,x.val.property,x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let _ : Finite ↥(gQ ⁻¹' {y}) := hFinite y (hDB hy)
    let _ : Finite ↥(Q ∩ g ⁻¹' {y}) := Finite.of_injective e e.injective
    exact ⟨Set.toFinite _, (Nat.card_congr e).trans (hCount y hy)⟩
  have hSurj (h : 0 < n) : D ⊆ g '' Q := by
    intro y hy
    have hypos : 0 < Nat.card ↥(gQ ⁻¹' {y}) := (hCount y hy).symm ▸ h
    obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hypos).1
    exact ⟨x.val,x.property,hx⟩
  refine ⟨n,hFib,⟨fun h ↦ ?_,?_⟩,hSurj⟩
  · obtain ⟨x,hx,hxy⟩ := hSurj h hy₀
    exact ⟨x,hx,hxy.symm ▸ hy₀⟩
  · rintro ⟨x,hx,hxD⟩
    let _ : Finite ↥(gQ ⁻¹' {g x}) := hFinite _ (hDB hxD)
    let _ : Nonempty ↥(gQ ⁻¹' {g x}) := ⟨⟨⟨x,hx⟩,rfl⟩⟩
    exact hCount _ hxD ▸ Nat.card_pos

end LeanGeometry.Ilmanen1995
