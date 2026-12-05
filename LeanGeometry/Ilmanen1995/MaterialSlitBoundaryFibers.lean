module

public import LeanGeometry.Ilmanen1995.FiniteSlitVertexVisits
public import LeanGeometry.Ilmanen1995.MaterialCommonSlitSubdivision
public import LeanGeometry.Ilmanen1995.SlitBoundaryBankFibers
import Mathlib.Data.Set.Card

/-! # Material projection fibers of the full common-slit graph -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {ι M : Type*} [TopologicalSpace M] {γ : ι → ℝ → M} {marks : Set M}
  {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}

local notation "E" => (Σ i, Fin (n i))
local notation "vertex" => periodicEdgeEndpoint γ p
local notation "V" => periodicGraphVertices γ p

/-- The original material path of each common-subdivision edge,
restricted to the normalized unit interval. -/
@[expose] public def materialSlitEdgePath (γ : ι → ℝ → M) (p : ∀ i, Fin (n i+1) → ℝ)
    (d : E) (t : I) : M :=
  periodicGraphEdgePath γ p d t.val

namespace MaterialIntervalSubdivision

variable (data : MaterialIntervalSubdivision γ marks n p)

/-- The full slit graph projection. The material endpoints used in the
quotient come from the original interval maps and common subdivision. -/
@[expose] public noncomputable def slitProjection (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) :
    SlitBoundaryOccurrence (slitDartContinuation vertex rotate) → M :=
  slitBoundaryProjection (slitDartContinuation vertex rotate)
    (slitDirectedEdgePath (materialSlitEdgePath γ p))
    (slitDirectedEdgePath_continue vertex rotate (materialSlitEdgePath γ p)
      (fun d ↦ (data.ends d).1) (fun d ↦ (data.ends d).2))

/-- Reading an occurrence in the full boundary returns its actual
normalized material path, with parameter reversal on the opposite bank. -/
@[simp] public theorem slitProjection_apply (rotate : ∀ x, Equiv.Perm {d // vertex d = x})
    (d : E × Bool) (t : I) :
    data.slitProjection rotate (slitBoundaryPoint (slitDartContinuation vertex rotate) d t) =
      slitDirectedEdgePath (materialSlitEdgePath γ p) d t := rfl

/-- The material projection is continuous on the full occurrence
boundary with the discrete topology on edge labels. -/
public theorem continuous_slitProjection [TopologicalSpace (E × Bool)] [DiscreteTopology (E × Bool)]
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) :
    Continuous (data.slitProjection rotate) := by
  apply continuous_slitBoundaryProjection
  rintro ⟨d,b⟩
  have hC : Continuous (materialSlitEdgePath γ p d) := (data.embed d).continuous
  cases b
  · exact hC
  · exact hC.comp unitInterval.symmHomeomorph.continuous

omit [TopologicalSpace M] in
private theorem vertex_mem_edgeEndpoints (d : E × Bool) :
    vertex d ∈ periodicGraphEdgeEndpoints γ p d.1 := by
  rcases d with ⟨d,b⟩
  cases b
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

include data

/-- Every open common-subdivision edge is disjoint from the entire
set of actual material graph vertices. -/
public theorem openEdge_disjoint_vertices (d : E) :
    Disjoint (periodicGraphOpenEdge γ p d) V := by
  apply disjoint_left.mpr
  rintro _ hx ⟨e,rfl⟩
  exact disjoint_left.mp (data.avoids_ends d e.1) hx (vertex_mem_edgeEndpoints e)

private theorem materialSlitEdgePath_mem_openEdge (d : E) (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    materialSlitEdgePath γ p d t ∈ periodicGraphOpenEdge γ p d := by
  rw [← data.interior d]
  exact ⟨t.val,⟨lt_of_le_of_ne t.2.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
    lt_of_le_of_ne t.2.2 (fun h ↦ h₁ (Subtype.ext h))⟩,rfl⟩

/-- Real interior parameters of all material paths avoid every vertex
of the full graph, including marks introduced by other slits. -/
public theorem materialSlitEdgePath_ne_vertex (d : E) (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1)
    {x : M} (hx : x ∈ V) : materialSlitEdgePath γ p d t ≠ x := by
  intro h
  exact disjoint_left.mp (data.openEdge_disjoint_vertices d)
    (data.materialSlitEdgePath_mem_openEdge d t h₀ h₁) (h.symm ▸ hx)

/-- The material image of the occurrence boundary is exactly the union
of the real closed edges. -/
public theorem range_slitProjection (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) :
    range (data.slitProjection rotate) = ⋃ d : E, periodicGraphClosedEdge γ p d := by
  apply subset_antisymm
  · rintro _ ⟨z,rfl⟩
    obtain ⟨⟨⟨d,b⟩,t⟩,rfl⟩ := Quotient.exists_rep z
    let u : I := if b then unitInterval.symm t else t
    refine mem_iUnion.mpr ⟨d,?_⟩
    rw [← data.carrier d]
    exact ⟨u.val,u.property,rfl⟩
  · intro x hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    rw [← data.carrier d] at hd
    obtain ⟨t,ht,rfl⟩ := hd
    exact ⟨slitBoundaryPoint (slitDartContinuation vertex rotate) (d,false) ⟨t,ht⟩,rfl⟩

/-- Common refinement preserves the material image of the full graph,
including every original arc and every slit. -/
public theorem range_slitProjection_eq_original_paths
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) :
    range (data.slitProjection rotate) = ⋃ i, γ i '' Set.Icc (0 : ℝ) 1 := by
  rw [data.range_slitProjection]
  rw [iUnion_sigma]
  exact iUnion_congr fun i ↦ (data.cover i).symm

/-- Outside the full embedded graph the material projection fiber is
empty. -/
public theorem slitProjection_fiber_eq_empty_of_notMem
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M}
    (hx : x ∉ ⋃ d : E, periodicGraphClosedEdge γ p d) :
    (data.slitProjection rotate) ⁻¹' ({x} : Set M) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  apply hx
  rw [← data.range_slitProjection rotate]
  exact ⟨z,hz⟩

/-- The fiber at a real graph vertex is canonically indexed by exactly
its actual outgoing edge-endpoint labels. -/
public noncomputable def slitProjectionVertexFiberEquiv
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M} (hx : x ∈ V) :
    {d // vertex d = x} ≃ ↥((data.slitProjection rotate) ⁻¹' ({x} : Set M)) :=
  slitBoundaryVertexFiberEquiv vertex rotate (materialSlitEdgePath γ p)
    (fun d ↦ (data.ends d).1) (fun d ↦ (data.ends d).2) x
    (fun d t h₀ h₁ ↦ data.materialSlitEdgePath_ne_vertex d t h₀ h₁ hx)

/-- The complete physical vertex fiber consists of the indicated corner
visits, one for each actual edge endpoint at the vertex. -/
public theorem slitProjection_fiber_eq_vertexCorners
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M} (hx : x ∈ V) :
    (data.slitProjection rotate) ⁻¹' ({x} : Set M) =
      range (fun d : {d // vertex d = x} ↦ slitBoundaryCorner (slitDartContinuation vertex rotate) d.val) :=
  slitBoundaryProjection_fiber_eq_vertexCorners vertex rotate (materialSlitEdgePath γ p)
    (fun d ↦ (data.ends d).1) (fun d ↦ (data.ends d).2) x
    (fun d t h₀ h₁ ↦ data.materialSlitEdgePath_ne_vertex d t h₀ h₁ hx)

/-- The number of boundary visits to a real vertex is its actual
incidence valence in the common subdivision. -/
public theorem slitProjection_card_vertex_fiber
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M} (hx : x ∈ V) :
    Nat.card ↥((data.slitProjection rotate) ⁻¹' ({x} : Set M)) = Nat.card {d // vertex d = x} :=
  Nat.card_congr (data.slitProjectionVertexFiberEquiv rotate hx).symm

/-- For a finite original family of arcs, the vertex fiber is finite
and nonempty, with an exact indexing by the graph valence. -/
public theorem slitProjection_finite_vertex_fiber [Finite ι]
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M} (hx : x ∈ V) :
    0 < Nat.card {d // vertex d = x} ∧ Nonempty
      (Fin (Nat.card {d // vertex d = x}) ≃ ↥((data.slitProjection rotate) ⁻¹' ({x} : Set M))) := by
  obtain ⟨d,hd⟩ := hx
  let : Nonempty {d // vertex d = x} := ⟨⟨d,hd⟩⟩
  let : Fintype {d // vertex d = x} := Fintype.ofFinite _
  refine ⟨Nat.card_pos,?_⟩
  let rays := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := {d // vertex d = x})).symm).symm
  exact ⟨rays.trans (data.slitProjectionVertexFiberEquiv rotate ⟨d,hd⟩)⟩

/-- At an interior parameter the material projection has exactly the
two distinct physical bank occurrences of that edge. No other edge
can contribute an occurrence there in the common subdivision. -/
public theorem slitProjection_fiber_eq_oppositeBanks
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) (d : E) (t : I°) :
    let s : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
    let next := slitDartContinuation vertex rotate
    let a := slitBoundaryPoint next (d,false) s
    let b := slitBoundaryPoint next (d,true) (unitInterval.symm s)
    (data.slitProjection rotate) ⁻¹' ({materialSlitEdgePath γ p d s} : Set M) = {a,b} ∧ a ≠ b := by
  intro s next a b
  have hd : materialSlitEdgePath γ p d s ∈ periodicGraphOpenEdge γ p d := by
    rw [← data.interior d]
    exact ⟨t.val,t.property,rfl⟩
  refine slitBoundaryProjection_fiber_eq_oppositeBanks next (materialSlitEdgePath γ p)
    (slitDirectedEdgePath_continue vertex rotate (materialSlitEdgePath γ p)
      (fun d' ↦ (data.ends d').1) (fun d' ↦ (data.ends d').2))
    d (data.embed d).injective t ?_
  intro j hj hx
  obtain ⟨u,hu⟩ := hx
  have hj' : materialSlitEdgePath γ p d s ∈ periodicGraphClosedEdge γ p j := by
    rw [← data.carrier j]
    exact ⟨u.val,u.property,hu⟩
  exact disjoint_left.mp (data.avoids_other d j hj.symm) hd hj'

/-- Every nonvertex of the closed graph is on one and only one open
edge. This supplies the unique physical edge for the two-bank formula. -/
public theorem existsUnique_openEdge_of_mem_graph_not_vertex {x : M}
    (hx : x ∈ ⋃ d : E, periodicGraphClosedEdge γ p d) (hV : x ∉ V) :
    ∃! d : E, x ∈ periodicGraphOpenEdge γ p d := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  have hd' : x ∈ periodicGraphOpenEdge γ p d := by
    rw [← data.carrier d] at hd
    obtain ⟨t,ht,rfl⟩ := hd
    have h0 : (⟨t,ht⟩ : I) ≠ 0 := by
      intro ht₀
      have ht' : t = 0 := congrArg Subtype.val ht₀
      subst t
      exact hV ⟨(d,false),(data.ends d).1.symm⟩
    have h1 : (⟨t,ht⟩ : I) ≠ 1 := by
      intro ht₁
      have ht' : t = 1 := congrArg Subtype.val ht₁
      subst t
      exact hV ⟨(d,true),(data.ends d).2.symm⟩
    exact data.materialSlitEdgePath_mem_openEdge d ⟨t,ht⟩ h0 h1
  refine ⟨d,hd',fun j hj ↦ ?_⟩
  by_contra hne
  have hJ : periodicGraphOpenEdge γ p j ⊆ periodicGraphClosedEdge γ p j :=
    image_mono Ioo_subset_Icc_self
  exact disjoint_left.mp (data.avoids_other d j (Ne.symm hne)) hd' (hJ hj)

/-- Over a nonvertex of the material graph there are exactly two
distinct occurrences. The edge and its original parameter are recovered
from the common subdivision. -/
public theorem slitProjection_fiber_pair_of_mem_graph_not_vertex
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M}
    (hx : x ∈ ⋃ d : E, periodicGraphClosedEdge γ p d) (hV : x ∉ V) :
    ∃ (d : E) (t : I°), materialSlitEdgePath γ p d ⟨t.val,Ioo_subset_Icc_self t.property⟩ = x ∧
      let s : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
      let next := slitDartContinuation vertex rotate
      let a := slitBoundaryPoint next (d,false) s
      let b := slitBoundaryPoint next (d,true) (unitInterval.symm s)
      (data.slitProjection rotate) ⁻¹' ({x} : Set M) = {a,b} ∧ a ≠ b := by
  obtain ⟨d,hd,_⟩ := data.existsUnique_openEdge_of_mem_graph_not_vertex hx hV
  rw [← data.interior d] at hd
  obtain ⟨t,ht,rfl⟩ := hd
  exact ⟨d,⟨t,ht⟩,rfl,data.slitProjection_fiber_eq_oppositeBanks rotate d ⟨t,ht⟩⟩


/-- In a globally ordered common subdivision, the visit at index (i)
is reached along the incoming bank of the following ray and leaves
along (i). The ordering can come directly from a local collar atlas. -/
public theorem slitProjection_ordered_vertex_enter (k : M → ℕ)
    (order : ∀ x, Fin (k x) ≃ {d // vertex d = x}) {x : M} (hx : x ∈ V) (i : Fin (k x)) :
    let rotate := vertexRotationOfCyclicOrder vertex k order
    let visit := (order x).trans (data.slitProjectionVertexFiberEquiv rotate hx)
    slitBoundaryPoint (slitDartContinuation vertex rotate)
      (slitDartReverse E (order x (finRotate (k x) i)).val) 1 = (visit i).val := by
  intro rotate visit
  exact slitBoundaryOrderedVertexFiber_enter vertex rotate (materialSlitEdgePath γ p)
    (fun d ↦ (data.ends d).1) (fun d ↦ (data.ends d).2) x
    (fun d t h₀ h₁ ↦ data.materialSlitEdgePath_ne_vertex d t h₀ h₁ hx)
    (order x) rfl i


/-- The canonical vertex-fiber correspondence reads its actual corner
in the full occurrence boundary. -/
@[simp] public theorem slitProjectionVertexFiberEquiv_apply
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M} (hx : x ∈ V)
    (d : {d // vertex d = x}) :
    (data.slitProjectionVertexFiberEquiv rotate hx d).val =
      slitBoundaryCorner (slitDartContinuation vertex rotate) d.val :=
  slitBoundaryVertexFiberEquiv_apply vertex rotate (materialSlitEdgePath γ p)
    (fun d ↦ (data.ends d).1) (fun d ↦ (data.ends d).2) x
    (fun d t h₀ h₁ ↦ data.materialSlitEdgePath_ne_vertex d t h₀ h₁ hx) d

/-- A vertex fiber is disjoint from all open occurrence intervals of
the full boundary, as well as from their projected material arcs. -/
public theorem slitProjection_vertex_fiber_disjoint_open_occurrences
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) {x : M} (hx : x ∈ V) :
    Disjoint ((data.slitProjection rotate) ⁻¹' ({x} : Set M))
      (⋃ d : E × Bool, slitBoundaryPoint (slitDartContinuation vertex rotate) d ''
        {t : I | t ≠ 0 ∧ t ≠ 1}) := by
  rw [data.slitProjection_fiber_eq_vertexCorners rotate hx]
  apply disjoint_left.mpr
  rintro _ ⟨d,rfl⟩ h
  obtain ⟨e,t,ht,het⟩ := mem_iUnion.mp h
  have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1
    (fun h₀ ↦ ht.1 (Subtype.ext h₀.symm))
  have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2
    (fun h₁ ↦ ht.2 (Subtype.ext h₁))
  exact slitBoundaryPoint_interior_ne_corner (slitDartContinuation vertex rotate) e d.val
    ⟨t.val,hpos,hlt⟩ het

/-- The number of visits above any material point in a finite graph is
its valence at a vertex, two on an open edge, and zero off the graph. -/
public theorem slitProjection_card_fiber [Finite ι]
    (rotate : ∀ x, Equiv.Perm {d // vertex d = x}) (x : M) :
    Nat.card ↥((data.slitProjection rotate) ⁻¹' ({x} : Set M)) =
      (by
        classical
        exact if x ∈ V then Nat.card {d // vertex d = x}
          else if x ∈ ⋃ d : E, periodicGraphClosedEdge γ p d then 2 else 0) := by
  classical
  by_cases hv : x ∈ V
  · rw [ite_eq_left hv]
    exact data.slitProjection_card_vertex_fiber rotate hv
  · rw [ite_eq_right hv]
    by_cases hx : x ∈ ⋃ d : E, periodicGraphClosedEdge γ p d
    · rw [ite_eq_left hx]
      obtain ⟨d,t,_,hPair,hNe⟩ := data.slitProjection_fiber_pair_of_mem_graph_not_vertex rotate hx hv
      rw [hPair]
      exact Set.ncard_pair hNe
    · rw [ite_eq_right hx, data.slitProjection_fiber_eq_empty_of_notMem rotate hx]
      exact Nat.card_of_isEmpty

end MaterialIntervalSubdivision

end LeanGeometry.Ilmanen1995
