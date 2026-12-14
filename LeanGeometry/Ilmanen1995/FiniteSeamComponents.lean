module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Enumerate the actual components of a compact material set -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ENNReal

/-- When a compact set has finitely many intrinsic connected components,
enumerate their actual images in the material space. Compactness, connectivity,
disjointness and additivity of every Borel measure hold for this enumeration. -/
public theorem exists_fin_connectedComponents_of_isCompact {M : Type*}
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {D : Set M} (hD : IsCompact D) (hFin : Finite (ConnectedComponents D)) :
    ∃ (n : ℕ) (K : Fin n → Set M),
      (∀ i, IsCompact (K i) ∧ IsConnected (K i)) ∧
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      (⋃ i, K i) = D ∧
      ∀ μ : Measure M, (∑ i, μ (K i)) = μ D := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : Fintype (ConnectedComponents D) := Fintype.ofFinite _
  let e := Fintype.equivFin (ConnectedComponents D)
  let K (i : Fin (Fintype.card (ConnectedComponents D))) : Set D :=
    ConnectedComponents.mk ⁻¹' {e.symm i}
  let C (i : Fin (Fintype.card (ConnectedComponents D))) : Set M := Subtype.val '' K i
  have hC (i : Fin (Fintype.card (ConnectedComponents D))) :
      IsCompact (C i) ∧ IsConnected (C i) := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm i)
    have hEq : K i = connectedComponent x := by
      simpa only [K, ← hx] using (connectedComponents_preimage_singleton (x := x))
    rw [show C i = Subtype.val '' connectedComponent x by rw [← hEq]]
    exact ⟨isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  have hDisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    apply disjoint_image_of_injective Subtype.val_injective
    refine disjoint_left.mpr fun x hx hy ↦ hij (e.symm.injective ?_)
    exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)
  have hCover : (⋃ i, C i) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, ⟨z, _, rfl⟩⟩ := mem_iUnion.mp hx
      exact z.property
    · intro hx
      let z : D := ⟨x,hx⟩
      refine mem_iUnion.mpr ⟨e (ConnectedComponents.mk z), z, ?_, rfl⟩
      change ConnectedComponents.mk z = e.symm (e (ConnectedComponents.mk z))
      exact (e.symm_apply_apply _).symm
  refine ⟨_, C, hC, hDisj, hCover, fun μ ↦ ?_⟩
  have hAdd := measure_biUnion_finset (μ := μ) (s := Finset.univ) (f := C)
    (fun _ _ _ _ hij ↦ hDisj hij) (fun i _ ↦ (hC i).1.isClosed.measurableSet)
  simp only [Finset.mem_univ, iUnion_true, hCover] at hAdd
  exact hAdd.symm

end LeanGeometry.Ilmanen1995
