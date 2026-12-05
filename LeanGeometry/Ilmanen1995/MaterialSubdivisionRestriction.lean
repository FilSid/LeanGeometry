module

public import LeanGeometry.Ilmanen1995.MaterialSideGermGraph

/-! # Retaining physical marks under an injective restriction of the original arcs -/

namespace LeanGeometry.Ilmanen1995.MaterialIntervalSubdivision

open Function Set

variable {X ι κ : Type*} {γ : ι → ℝ → X}
  {V : Set X} {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}

local notation "E" => Σ i, Fin (n i)

/-- Restrict the arc indices without changing the index of any retained
parameter cell or its endpoint flags. -/
@[expose] public def retainedEdge (k : κ ↪ ι) (n : ι → ℕ) :
    (Σ i : κ, Fin (n (k i))) ↪ (Σ i, Fin (n i)) where
  toFun d := ⟨k d.1,d.2⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hi : i = i' := k.injective (congrArg Sigma.fst he)
    subst i'
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

variable (k : κ ↪ ι)

local notation "γ₀" => γ ∘ k
local notation "p₀" => fun i : κ ↦ p (k i)
local notation "E₀" => Σ i : κ, Fin (n (k i))
local notation "edge" => retainedEdge k n

/-- The normalized physical edge path is unchanged by retaining a subset
of the original arcs. -/
public theorem edgePath_retainedEdge (d : E₀) :
    periodicGraphEdgePath γ₀ p₀ d = periodicGraphEdgePath γ p (edge d) := rfl

public theorem closed_retainedEdge (d : E₀) :
    periodicGraphClosedEdge γ₀ p₀ d = periodicGraphClosedEdge γ p (edge d) := rfl

public theorem open_retainedEdge (d : E₀) :
    periodicGraphOpenEdge γ₀ p₀ d = periodicGraphOpenEdge γ p (edge d) := rfl

public theorem endpoint_retainedEdge (d : E₀) (b : Bool) :
    periodicEdgeEndpoint γ₀ p₀ (d,b) = periodicEdgeEndpoint γ p (edge d,b) := rfl

variable [TopologicalSpace X] (data : MaterialIntervalSubdivision γ V n p)

include data in
/-- Discard inactive original arcs while retaining the full set of
physical marks. In particular a mark belonging to a discarded arc still
splits every retained arc on which it lies. -/
public theorem restrict_arcs :
    MaterialIntervalSubdivision (γ ∘ k) V (fun i ↦ n (k i)) (fun i ↦ p (k i)) where
  ordered i := data.ordered (k i)
  times i := data.times (k i)
  nodes i := data.nodes (k i)
  cover i := data.cover (k i)
  embed d := data.embed (edge d)
  carrier d := data.carrier (edge d)
  interior d := data.interior (edge d)
  ends d := data.ends (edge d)
  avoids_marks d := data.avoids_marks (edge d)
  avoids_ends d e := data.avoids_ends (edge d) (edge e)
  avoids_other d e h := data.avoids_other (edge d) (edge e) (fun he ↦ h ((retainedEdge k n).injective he))
  meet d e h := data.meet (edge d) (edge e) (fun he ↦ h ((retainedEdge k n).injective he))

include data in
/-- The closed graph of the restricted subdivision is the union of the
retained original physical arcs, with the original closed subedges. -/
public theorem iUnion_closed_retainedEdge_eq :
    (⋃ d : E₀, periodicGraphClosedEdge γ₀ p₀ d) = ⋃ i : κ, γ (k i) '' Icc (0 : ℝ) 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i,j⟩,hj⟩ := mem_iUnion.mp hx
    have hj' : x ∈ periodicGraphClosedEdge γ p ⟨k i,j⟩ := hj
    exact mem_iUnion.mpr ⟨i,(data.cover (k i)).symm ▸ mem_iUnion.mpr ⟨j,hj'⟩⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (data.cover (k i) ▸ hi)
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩

include data in
/-- An old vertex on the retained closed graph is a vertex of the
restriction. A discarded arc cannot turn its contact with a surviving
edge into an unmarked interior point. -/
public theorem vertices_restrict_arcs_eq :
    periodicGraphVertices γ₀ p₀ =
      periodicGraphVertices γ p ∩ (⋃ d : E₀, periodicGraphClosedEdge γ₀ p₀ d) := by
  ext x
  constructor
  · rintro ⟨⟨d,b⟩,hb⟩
    have hb' : periodicEdgeEndpoint γ p (edge d,b) = x := hb
    refine ⟨⟨(edge d,b),hb'⟩,mem_iUnion.mpr ⟨d,?_⟩⟩
    have hEdge : x ∈ periodicGraphClosedEdge γ p (edge d) := by
      rw [← data.carrier]
      cases b
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,(data.ends (edge d)).1.trans hb'⟩
      · exact ⟨1,⟨zero_le_one,le_rfl⟩,(data.ends (edge d)).2.trans hb'⟩
    exact hEdge
  · rintro ⟨hx,hG⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp hG
    have hd' : x ∈ periodicGraphClosedEdge γ p (edge d) := hd
    obtain ⟨b,hb,_⟩ := data.existsUnique_edgeEndpoint_of_mem_closedEdge_vertex (edge d) hd' hx
    exact ⟨(d,b),hb⟩

end LeanGeometry.Ilmanen1995.MaterialIntervalSubdivision
