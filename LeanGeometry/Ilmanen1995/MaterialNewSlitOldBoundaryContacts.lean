module

public import LeanGeometry.Ilmanen1995.MaterialPrefixFaceFrontier
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary

/-! # Where a new closed material slit can meet the old boundary -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

/-- The interior of the next material slit lies in the actual open
preceding face. Earlier cuts cannot pass through that open trace. -/
public theorem open_newSlit_subset_prefix {M : Type*} [TopologicalSpace M] {U : Set M}
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) :
    F.path ⟨f,k⟩ '' I° ⊆ F.prefixFace f k.val := by
  intro x hx
  refine ⟨F.open_path_subset_face ⟨f,k⟩ hx,?_⟩
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  exact disjoint_left.mp (F.disjoint_open_path_closed_path_of_earlier f j.property) hx hj

/-- An old lifted boundary visit can project to the new closed slit only
at its two actual material tips. -/
public theorem oldBoundary_project_eq_tip_of_mem_newSlit {M : Type*} [TopologicalSpace M]
    [LocallyConnectedSpace M] {U : Set M} (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (hU : IsOpen U) (k : Fin (F.cuts f).length)
    (z : ↥(MaterialCutOpen.boundary (F.prefixFace f k.val)))
    (hz : z.val.project.val ∈ F.path ⟨f,k⟩ '' (I : Set ℝ)) :
    z.val.project.val = F.path ⟨f,k⟩ 0 ∨ z.val.project.val = F.path ⟨f,k⟩ 1 := by
  obtain ⟨t,ht,he⟩ := hz
  by_cases ht0 : t = 0
  · exact Or.inl (he.symm.trans (congrArg (F.path ⟨f,k⟩) ht0))
  by_cases ht1 : t = 1
  · exact Or.inr (he.symm.trans (congrArg (F.path ⟨f,k⟩) ht1))
  have hInt : t ∈ I° :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
  have hIn : z.val.project.val ∈ F.prefixFace f k.val :=
    F.open_newSlit_subset_prefix f k ⟨t,hInt,he⟩
  have hzFront : z.val.project.val ∈ frontier (F.prefixFace f k.val) := z.property
  rw [(F.isOpen_prefixFace f hU k.val).frontier_eq] at hzFront
  exact (hzFront.2 hIn).elim

/-- The two physical endpoints of an actual cut are distinct. -/
public theorem newSlit_tips_ne {M : Type*} [TopologicalSpace M] {U : Set M}
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) :
    F.path ⟨f,k⟩ 0 ≠ F.path ⟨f,k⟩ 1 := by
  intro h
  have he : (0 : I) = 1 := (F.embedding f k).injective h
  exact zero_ne_one he

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
