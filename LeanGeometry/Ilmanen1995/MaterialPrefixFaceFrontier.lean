module

public import LeanGeometry.Ilmanen1995.MaterialPrefixSubdivisionWindows
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
import all LeanGeometry.Ilmanen1995.MaterialFinalFaces

/-! # Material successor cuts and the actual physical frontier of a prefix -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Set Topology

local notation "I" => Icc (0 : ℝ) 1

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

local notation "C" => connectedComponentIn U (Subtype.val (MaterialFaceSlitFamily.representative F f))

/-- Advancing by the next actual cut adds its whole closed trace. -/
public theorem prefixClosedSlits_succ (j : Fin (F.cuts f).length) :
    F.prefixClosedSlits f (j.val+1) = F.prefixClosedSlits f j.val ∪ F.path ⟨f,j⟩ '' I := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    by_cases h : d.val.val < j.val
    · exact Or.inl (mem_iUnion.mpr ⟨⟨d.val,h⟩,hd⟩)
    · have he : d.val = j := Fin.ext ((Nat.lt_succ_iff.mp d.property).antisymm (le_of_not_gt h))
      exact Or.inr (he ▸ hd)
  · rintro (hx | hx)
    · obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨d.val,d.property.trans (Nat.lt_succ_self _)⟩,hd⟩
    · exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_self _⟩,hx⟩

/-- Each successor face is exactly the previous face with the new closed
material path removed, including both endpoints. -/
public theorem prefixFace_succ_eq_sdiff (j : Fin (F.cuts f).length) :
    F.prefixFace f (j.val+1) = F.prefixFace f j.val \ F.path ⟨f,j⟩ '' I := by
  unfold prefixFace
  rw [F.prefixClosedSlits_succ f j,sdiff_sdiff]

/-- Old and successor faces agree throughout every window disjoint from
the actual new path. -/
public theorem inter_prefixFace_succ_eq (j : Fin (F.cuts f).length) {W : Set M}
    (hW : Disjoint W (F.path ⟨f,j⟩ '' I)) :
    W ∩ F.prefixFace f j.val = W ∩ F.prefixFace f (j.val+1) := by
  rw [F.prefixFace_succ_eq_sdiff f j]
  exact subset_antisymm
    (fun _ hx ↦ ⟨hx.1,hx.2,disjoint_left.mp hW hx.1⟩)
    (inter_subset_inter_right W sdiff_subset)

/-- Off the new closed material path there is always a physical open
neighborhood of exact agreement. -/
public theorem exists_prefixFace_succ_comparisonWindow (j : Fin (F.cuts f).length)
    {x : M} (hx : x ∉ F.path ⟨f,j⟩ '' I) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ Disjoint W (F.path ⟨f,j⟩ '' I) ∧
      W ∩ F.prefixFace f j.val = W ∩ F.prefixFace f (j.val+1) := by
  let K := F.path ⟨f,j⟩ '' I
  have hDisj : Disjoint Kᶜ K := disjoint_left.mpr fun _ h h' ↦ h h'
  exact ⟨Kᶜ,(F.isClosed_closed_path ⟨f,j⟩).isOpen_compl,hx,hDisj,
    F.inter_prefixFace_succ_eq f j hDisj⟩

/-- Every prefix has the same physical closure as the original face. -/
public theorem closure_prefixFace (n : ℕ) (hC : IsOpen C) :
    closure (F.prefixFace f n) = closure C := by
  refine subset_antisymm (closure_mono sdiff_subset) ?_
  rw [← F.closure_finalFace f hC]
  exact closure_mono (F.finalFace_subset_prefixFace f n)

/-- The prefix frontier consists of the original material frontier and
exactly the active closed slit traces of the chosen face. -/
public theorem frontier_prefixFace (n : ℕ) (hC : IsOpen C) :
    frontier (F.prefixFace f n) = frontier C ∪ F.prefixClosedSlits f n := by
  have hOpen : IsOpen (F.prefixFace f n) := hC.sdiff (F.isClosed_prefixClosedSlits f n)
  have hK : F.prefixClosedSlits f n ⊆ closure C :=
    iUnion_subset fun j ↦ F.closed_path_subset_face_closure ⟨f,j.val⟩
  rw [hOpen.frontier_eq,F.closure_prefixFace f n hC,hC.frontier_eq,prefixFace]
  ext x
  simp only [mem_sdiff,mem_union,not_and_or,not_not]
  exact ⟨fun ⟨hx,h⟩ ↦ h.imp (And.intro hx) id,
    fun h ↦ h.elim (fun ⟨hx,hC'⟩ ↦ ⟨hx,Or.inl hC'⟩) (fun hKx ↦ ⟨hK hKx,Or.inr hKx⟩)⟩

/-- Prefix boundary points persist as physical boundary points after
inserting all remaining cuts. -/
public theorem frontier_prefixFace_subset_final (n : ℕ) (hC : IsOpen C) :
    frontier (F.prefixFace f n) ⊆ frontier (F.finalFace f) := by
  rw [F.frontier_prefixFace f n hC,F.frontier_finalFace f hC]
  exact union_subset_union_right _ (F.prefixClosedSlits_subset_closedFaceSlits f n)

variable {ι : Type*} (depth : ConnectedComponents ↥U → ℕ) (α : ι → ℝ → M)

local notation "G" => (⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth

/-- For a selected face, the prefix frontier is exactly the part of the
final frontier belonging to the retained physical carrier. Inactive
endpoint contacts on retained traces are included in this equality. -/
public theorem frontier_prefixFace_eq_final_inter_selectedCarrier
    (hC : IsOpen C) (hOutside : ∀ i, Disjoint (α i '' I) U)
    (hOriginal : frontier C ⊆ ⋃ i, α i '' I) :
    frontier (F.prefixFace f (depth f)) = frontier (F.finalFace f) ∩ G := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    refine ⟨F.frontier_prefixFace_subset_final f (depth f) hC hx,?_⟩
    rw [F.frontier_prefixFace f (depth f) hC] at hx
    rcases hx with hx | hx
    · exact Or.inl (hOriginal hx)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨f,j.val⟩,j.property⟩,hj⟩)
  · rintro x ⟨hFinal,hGraph⟩
    have hClosure : x ∈ closure C :=
      F.closure_finalFace f hC ▸ frontier_subset_closure hFinal
    rw [F.frontier_prefixFace f (depth f) hC]
    by_cases hx : x ∈ C
    · have hxU : x ∈ U := connectedComponentIn_subset _ _ hx
      rcases hGraph with hOld | hSlit
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hOld
        exact (disjoint_left.mp (hOutside i) hi hxU).elim
      · obtain ⟨⟨⟨g,j⟩,hj⟩,hSlit⟩ := mem_iUnion.mp hSlit
        have hEq : g = f := (F.original_label (F.slit_inter_original_face ⟨g,j⟩
          ⟨hSlit,hxU⟩)).symm.trans (F.original_label hx)
        subst g
        exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hSlit⟩)
    · exact Or.inl (hC.frontier_eq.symm ▸ ⟨hClosure,hx⟩)

variable {marks : Set M} {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "j₀" => MaterialFaceSlitFamily.prefixArcEmbedding F (ι := ι) depth
local notation "E₀" => Σ i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth, Fin (n (j₀ i))
local notation "γ₀" => MaterialFaceSlitFamily.prefixArcs F depth α
local notation "p₀" => fun i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth ↦ p (j₀ i)
local notation "Graph₀" => ⋃ e : E₀, periodicGraphClosedEdge γ₀ p₀ e

include data in
/-- The actual retained closed subedges give the exact part of the final
physical frontier that belongs to the prefix. -/
public theorem frontier_prefixFace_eq_final_inter_retainedGraph
    (hC : IsOpen C) (hOutside : ∀ i, Disjoint (α i '' I) U)
    (hOriginal : frontier C ⊆ ⋃ i, α i '' I) :
    frontier (F.prefixFace f (depth f)) = frontier (F.finalFace f) ∩ Graph₀ := by
  rw [F.prefix_closedGraph_eq depth α data]
  exact F.frontier_prefixFace_eq_final_inter_selectedCarrier f depth α hC hOutside hOriginal

include data in
/-- A genuine final closed boundary lift over a retained subedge has
its entire physical projection in the prefix frontier. -/
public theorem closed_finalLift_project_mem_prefixFrontier
    (hC : IsOpen C) (hOutside : ∀ i, Disjoint (α i '' I) U)
    (hOriginal : frontier C ⊆ ⋃ i, α i '' I)
    (e : E₀) (L : I → ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hL : ∀ t, (L t).val.project.val = periodicGraphEdgePath γ₀ p₀ e t.val)
    (t : I) :
    (L t).val.project.val ∈ frontier (F.prefixFace f (depth f)) := by
  rw [F.frontier_prefixFace_eq_final_inter_retainedGraph f depth α data hC hOutside hOriginal]
  refine ⟨(L t).property,mem_iUnion.mpr ⟨e,?_⟩⟩
  rw [← (F.restrict_commonSubdivision_prefix depth α data).carrier e,hL t]
  exact mem_image_of_mem _ t.property

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
