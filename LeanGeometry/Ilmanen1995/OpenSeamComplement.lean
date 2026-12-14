module

public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Fintype.EquivFin

/-! # Partition an open complement into its actual open components -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

/-- A finite connected-component quotient of an open set gives a finite
partition by connected open subsets. Each component's frontier is in the
frontier of the whole open set. -/
public theorem exists_fin_connectedComponents_of_isOpen {M : Type*}
    [TopologicalSpace M] [LocallyConnectedSpace M] {U : Set M} (hU : IsOpen U)
    (hFin : Finite (ConnectedComponents U)) :
    ∃ (n : ℕ) (Q : Fin n → Set M),
      (∀ i, IsOpen (Q i) ∧ IsConnected (Q i) ∧ frontier (Q i) ⊆ frontier U) ∧
      Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) ∧ (⋃ i, Q i) = U := by
  classical
  let : LocallyConnectedSpace U := hU.locallyConnectedSpace
  let : Fintype (ConnectedComponents U) := Fintype.ofFinite _
  let e := Fintype.equivFin (ConnectedComponents U)
  let K (i : Fin (Fintype.card (ConnectedComponents U))) : Set U :=
    ConnectedComponents.mk ⁻¹' {e.symm i}
  let Q (i : Fin (Fintype.card (ConnectedComponents U))) : Set M := Subtype.val '' K i
  have hSubset (i : Fin (Fintype.card (ConnectedComponents U))) : Q i ⊆ U := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hData (i : Fin (Fintype.card (ConnectedComponents U))) :
      IsOpen (Q i) ∧ IsConnected (Q i) ∧ frontier (Q i) ⊆ frontier U := by
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe (e.symm i)
    have hK : K i = connectedComponent x := by
      simpa only [K, ← hx] using (connectedComponents_preimage_singleton (x := x))
    have hOpen : IsOpen (Q i) :=
      hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hK ▸ isOpen_connectedComponent)
    have hConnected : IsConnected (Q i) := by
      change IsConnected (Subtype.val '' K i)
      rw [hK]
      exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    refine ⟨hOpen,hConnected,?_⟩
    intro z hz
    have hCl : z ∈ closure U := closure_mono (hSubset i) hz.1
    refine ⟨hCl,?_⟩
    rw [hU.interior_eq]
    intro hzU
    have hKCl : IsClosed (K i) := hK ▸ isClosed_connectedComponent
    let a : U := ⟨z,hzU⟩
    have ha : a ∈ closure (K i) := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      exact hz.1
    have ha' : a ∈ K i := hKCl.closure_eq ▸ ha
    have hzQ : z ∈ Q i := ⟨a,ha',rfl⟩
    exact hz.2 (hOpen.interior_eq.symm ▸ hzQ)
  have hDisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    apply disjoint_image_of_injective Subtype.val_injective
    refine disjoint_left.mpr fun x hx hy ↦ hij (e.symm.injective ?_)
    exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)
  refine ⟨_,Q,hData,hDisj,subset_antisymm (iUnion_subset hSubset) ?_⟩
  intro z hz
  let a : U := ⟨z,hz⟩
  refine mem_iUnion.mpr ⟨e (ConnectedComponents.mk a),a,?_,rfl⟩
  change ConnectedComponents.mk a = e.symm (e (ConnectedComponents.mk a))
  exact (e.symm_apply_apply _).symm

end LeanGeometry.Ilmanen1995
