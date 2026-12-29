module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Clopen

/-! # Countable compact covers of preconnected spaces

A locally finite refinement of compact neighborhoods grows a compact set
to contain every member of the refinement meeting it. Iterating from a
single point gives a countable union that is both open and closed.
-/

public section
namespace LeanGeometry

open Set

/-- Weak local compactness and paracompactness imply σ-compactness
on any preconnected space, without separation hypotheses. -/
theorem sigmaCompactSpace_of_preconnected_paracompact (X : Type*) [TopologicalSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [ParacompactSpace X] :
    SigmaCompactSpace X := by
  classical
  rcases isEmpty_or_nonempty X with h | hx
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, eq_univ_iff_forall.mpr fun y ↦ isEmptyElim y⟩
  obtain ⟨x⟩ := hx
  choose K hc hk using fun p : X ↦ exists_compact_mem_nhds p
  have ht : ⋃ p, interior (K p) = univ := by
    exact iUnion_eq_univ_iff.mpr fun p ↦ ⟨p, mem_interior_iff_mem_nhds.mpr (hk p)⟩
  obtain ⟨U, ho, hu, hf, hs⟩ := precise_refinement _ (fun _ ↦ isOpen_interior) ht
  let grow := fun A : Set X ↦ ⋃ p ∈ {i | (U i ∩ A).Nonempty}, K p
  let C : ℕ → Set X := Nat.rec (motive := fun _ ↦ Set X) {x} fun _ A ↦ grow A
  have hC (n : ℕ) : IsCompact (C n) := by
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact (hf.finite_nonempty_inter_compact ih).isCompact_biUnion (fun p _ ↦ hc p)
  let S := ⋃ n, C n
  have hU (p z : X) (hz : z ∈ U p) (hz' : z ∈ S) : U p ⊆ S := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz'
    intro y hy
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    exact mem_iUnion₂.mpr ⟨p, ⟨z, hz, hn⟩, interior_subset (hs p hy)⟩
  have hS : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨p, hp⟩ := iUnion_eq_univ_iff.mp hu y
      exact ⟨U p, fun z hz hz' ↦ hy (hU p z hz hz' hp), ho p, hp⟩
    · rw [isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨p, hp⟩ := iUnion_eq_univ_iff.mp hu y
      exact ⟨U p, hU p y hp hy, ho p, hp⟩
  exact ⟨C, hC, hS.eq_univ ⟨x, mem_iUnion.mpr ⟨0, mem_singleton x⟩⟩⟩

end LeanGeometry
