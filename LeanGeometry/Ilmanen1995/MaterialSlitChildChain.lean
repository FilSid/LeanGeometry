module

public import LeanGeometry.Ilmanen1995.FiniteIntervalChildConcatenation
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.MaterialSlitBoundaryFibers

/-! # The exact ordered child chain of an actual material slit -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set Topology
open scoped unitInterval

variable {M J : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : J → ℝ → M)
  {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}

local notation "Γ" => Sum.elim α F.path

/-- The children of a particular actual slit, indexed in its prescribed
direction, are exactly the full graph labels with that slit as parent. -/
@[expose] public def slitChildLabels (d : F.Cut) (b : Bool) :
    Fin (n (Sum.inr d)) ≃ {e : (Σ i : J ⊕ F.Cut, Fin (n i)) // e.1 = Sum.inr d} where
  toFun j := ⟨⟨Sum.inr d,materialSubdivisionCellIndex b j⟩,rfl⟩
  invFun e := (materialSubdivisionCellIndex b).symm (e.property ▸ e.val.2)
  left_inv j := (materialSubdivisionCellIndex b).symm_apply_apply j
  right_inv := by
    rintro ⟨⟨i,j⟩,hi⟩
    change i = Sum.inr d at hi
    subst i
    exact Subtype.ext (congrArg (Sigma.mk (Sum.inr d))
      ((materialSubdivisionCellIndex b).apply_symm_apply j))

variable (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p) (d : F.Cut)

local notation "nodes" => p (Sum.inr d)
local notation "N" => n (Sum.inr d)
local notation "P" => materialSubdivisionDirectedParameter nodes (data.node_mem_unitInterval _)
local notation "path" => materialSubdivisionDirectedPath (F.path d) nodes

/-- Both directed orders read the same stored graph subedges, with the
physical direction flag controlling the endpoint and parameter reflection. -/
public theorem slitChildPath_eq_directedGraphEdge (b : Bool) (j : Fin N) (t : I) :
    path b j t = slitDirectedEdgePath (materialSlitEdgePath Γ p)
      ((F.slitChildLabels (J := J) (n := n) d b j).val,b) t := by
  exact materialSubdivisionDirectedPath_eq_refined (α := Sum.elim α F.path) (q := p)
    (Sum.inr d) b j t

private theorem injective_directedSlit (b : Bool) :
    Injective (slitDirectedEdgePath (fun _ : Unit ↦ fun t : I ↦ F.path d t.val) ((),b)) := by
  have h : Injective (fun t : I ↦ F.path d t.val) := (F.embedding d.1 d.2).injective
  cases b
  · exact h
  · exact h.comp unitInterval.symm_involutive.injective

include data in
/-- Equality of physical child parameters identifies only a common
interior point of the same directed child or an adjacent terminal and
initial parameter. The parent slit is embedded, so no additional physical
collisions are possible. -/
public theorem slitChildPath_eq_iff (b : Bool) (j k : Fin N) (s t : I) :
    path b j s = path b k t ↔
      (j = k ∧ s = t) ∨ (j.val + 1 = k.val ∧ s = 1 ∧ t = 0) ∨
        (k.val + 1 = j.val ∧ t = 1 ∧ s = 0) := by
  rw [← materialSubdivisionDirectedPath_readout (F.path d) nodes (data.node_mem_unitInterval _) b j s,
    ← materialSubdivisionDirectedPath_readout (F.path d) nodes (data.node_mem_unitInterval _) b k t,
    (F.injective_directedSlit d b).eq_iff]
  exact materialSubdivisionDirectedParameter_eq_iff nodes (data.node_mem_unitInterval _)
    (data.ordered _).2.1 b j k s t

include data in
/-- Every point of the directed parent slit has an actual common child
parameter. Its index lies in the original finite subdivision, with no
assumption about marks from future cuts. -/
public theorem slitChildDirectedParameter_surjective (b : Bool) :
    Surjective (fun z : Fin N × I ↦ P b z.1 z.2) := by
  intro u
  let v := if b then unitInterval.symm u else u
  have hu : F.path d v.val ∈ ⋃ j : Fin N, range (path b j) := by
    have hCov := data.directedPaths_cover (Sum.inr d) b
    change (⋃ j : Fin N, range (path b j)) = F.path d '' I at hCov
    rw [hCov]
    exact mem_image_of_mem _ v.property
  obtain ⟨j,t,ht⟩ := mem_iUnion.mp hu
  refine ⟨(j,t),?_⟩
  apply F.injective_directedSlit d b
  exact (materialSubdivisionDirectedPath_readout (F.path d) nodes (data.node_mem_unitInterval _)
    b j t).trans ht

include data in
/-- The first and last directed child parameters land exactly at the
endpoint times of the original closed slit, including reverse traversal. -/
public theorem slitChildDirectedParameter_endpoints (b : Bool) (j k : Fin N)
    (hj : j.val = 0) (hk : k.val + 1 = N) :
    P b j 0 = 0 ∧ P b k 1 = 1 := by
  have h0 : j.castSucc = 0 := Fin.ext hj
  have h1 : k.succ = Fin.last N := Fin.ext hk
  have hq0 : nodes 0 = 0 := (data.ordered _).2.2.1
  have hq1 : nodes (Fin.last N) = 1 := (data.ordered _).2.2.2
  constructor <;> apply Subtype.ext <;> cases b <;>
    simp [materialSubdivisionDirectedParameter,materialSubdivisionDirectedNode,h0,h1,hq0,hq1,
      Fin.rev_zero,Fin.rev_last]

include data in
/-- Consecutive lifted children of an actual slit glue to one continuous
closed lifted shore. Their seam hypothesis is equality in the cut-open
boundary; the projection follows the exact physical slit, while the first
and last lifted endpoints are retained. -/
public theorem exists_closedSlitShore_of_directedChildren [T2Space M] {A : Set M}
    (b : Bool) (γ : Fin N → I → ↥(MaterialCutOpen.boundary A))
    (hC : ∀ j, Continuous (γ j))
    (hJoin : ∀ j k : Fin N, j.val + 1 = k.val → γ j 1 = γ k 0)
    (hRead : ∀ j t, (γ j t).val.project.val = path b j t) :
    ∃ L : I → ↥(MaterialCutOpen.boundary A), IsClosedEmbedding L ∧
      (∀ j t, L (P b j t) = γ j t) ∧
      (∀ t, (L t).val.project.val =
        slitDirectedEdgePath (fun _ : Unit ↦ fun u : I ↦ F.path d u.val) ((),b) t) ∧
      (∀ j k : Fin N, j.val = 0 → k.val + 1 = N →
        L 0 = γ j 0 ∧ L 1 = γ k 1) ∧
      ∀ R : I → ↥(MaterialCutOpen.boundary A), (∀ j t, R (P b j t) = γ j t) → R = L := by
  have hCover := F.slitChildDirectedParameter_surjective α data d b
  obtain ⟨L,hL,hReadL,hUnique⟩ := exists_closedPath_of_materialSubdivisionDirectedChildren nodes
    (data.node_mem_unitInterval _) (data.ordered _).2.1 b hCover γ hC hJoin
  have hProject (t : I) : (L t).val.project.val =
        slitDirectedEdgePath (fun _ : Unit ↦ fun u : I ↦ F.path d u.val) ((),b) t := by
    obtain ⟨⟨j,s⟩,rfl⟩ := hCover t
    rw [hReadL,hRead]
    exact (materialSubdivisionDirectedPath_readout (F.path d) nodes
      (data.node_mem_unitInterval _) b j s).symm
  have hInj : Injective L := by
    intro s t h
    apply F.injective_directedSlit d b
    rw [← hProject s,← hProject t,h]
  let _ : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  refine ⟨L,hL.isClosedEmbedding hInj,hReadL,hProject,?_,hUnique⟩
  intro j k hj hk
  obtain ⟨h0,h1⟩ := F.slitChildDirectedParameter_endpoints α data d b j k hj hk
  exact ⟨by simpa only [h0] using hReadL j 0,by simpa only [h1] using hReadL k 1⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
