module

public import LeanGeometry.Ilmanen1995.MaterialSubdivisionRestriction
public import LeanGeometry.Ilmanen1995.MaterialFinalFaces

/-! # Physical edges of an arbitrary prefix of the common material slit chains -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set Topology

local notation "I" => Icc (0 : ℝ) 1

variable {M ι : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (depth : ConnectedComponents ↥U → ℕ)

/-- An actual cut of the complete family whose original insertion index
belongs to the selected prefix of its own material face. -/
public abbrev ActivePrefixCut := {c : F.Cut // c.2.val < depth c.1}

/-- The original arc indices and exactly the active slit indices. -/
@[expose] public def prefixArcEmbedding : (ι ⊕ F.ActivePrefixCut depth) ↪ (ι ⊕ F.Cut) where
  toFun := Sum.map id Subtype.val
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr b => exact (Sum.inl_ne_inr (show (Sum.inl a : ι ⊕ F.Cut) = Sum.inr b.val from h)).elim
    | inr a =>
      cases b with
      | inl b => exact (Sum.inr_ne_inl (show (Sum.inr a.val : ι ⊕ F.Cut) = Sum.inl b from h)).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

/-- Physical original and slit paths of the prefix are the same paths
from the complete family on the retained labels. -/
@[expose] public noncomputable def prefixArcs (α : ι → ℝ → M) :
    (ι ⊕ F.ActivePrefixCut depth) → ℝ → M :=
  Sum.elim α F.path ∘ F.prefixArcEmbedding depth

/-- The actual union removed by the selected slit prefixes. -/
@[expose] public noncomputable def prefixSlitCarrier : Set M :=
  ⋃ c : F.ActivePrefixCut depth, F.path c.val '' I

/-- All remaining closed slit traces, including endpoint contacts with
the retained original and previously inserted arcs. -/
@[expose] public noncomputable def inactiveSlitCarrier : Set M :=
  ⋃ c : {c : F.Cut // ¬ c.2.val < depth c.1}, F.path c.val '' I

/-- The inactive slit carrier is closed in the physical material
surface. Its complement is an actual open comparison window. -/
public theorem isClosed_inactiveSlitCarrier [Finite (ConnectedComponents ↥U)] :
    IsClosed (F.inactiveSlitCarrier depth) := by
  apply isClosed_iUnion_of_finite
  intro c
  rw [image_eq_range]
  exact (F.embedding c.val.1 c.val.2).isClosed_range

variable (α : ι → ℝ → M) {marks : Set M} {n : ι ⊕ F.Cut → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "Γ" => Sum.elim α F.path
local notation "j₀" => MaterialFaceSlitFamily.prefixArcEmbedding F (ι := ι) depth
local notation "E₀" => Σ i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth, Fin (n (j₀ i))
local notation "γ₀" => MaterialFaceSlitFamily.prefixArcs F depth α
local notation "p₀" => fun i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth ↦ p (j₀ i)

include data in
/-- The common subdivision for the prefix keeps exactly the retained
arcs with their complete original parameter subdivisions and all marks. -/
public theorem restrict_commonSubdivision_prefix :
    MaterialIntervalSubdivision γ₀ marks (fun i ↦ n (j₀ i)) p₀ :=
  data.restrict_arcs j₀

include data in
/-- The prefix closed graph is precisely the original physical graph
plus the selected closed slit traces. The construction does not discard
subdivision points on original arcs or on retained slit arcs. -/
public theorem prefix_closedGraph_eq :
    (⋃ e : E₀, periodicGraphClosedEdge γ₀ p₀ e) =
      (⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth := by
  unfold prefixArcs
  rw [data.iUnion_closed_retainedEdge_eq j₀]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    cases i with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    | inr c => exact Or.inr (mem_iUnion.mpr ⟨c,hi⟩)
  · rintro (h | h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · obtain ⟨c,hc⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨Sum.inr c,hc⟩

include data in
/-- Among all marked vertices of the complete chain, precisely those
lying on the retained graph are physical vertices of the prefix. -/
public theorem prefix_vertices_eq :
    periodicGraphVertices γ₀ p₀ =
      periodicGraphVertices Γ p ∩ ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth) := by
  calc
    _ = periodicGraphVertices Γ p ∩ (⋃ e : E₀, periodicGraphClosedEdge γ₀ p₀ e) :=
      data.vertices_restrict_arcs_eq j₀
    _ = _ := by rw [F.prefix_closedGraph_eq depth α data]

private theorem prefixArcEmbedding_ne_inactive (c : F.Cut) (hc : ¬ c.2.val < depth c.1)
    (i : ι ⊕ F.ActivePrefixCut depth) : j₀ i ≠ Sum.inr c := by
  intro he
  cases i with
  | inl i =>
    exact Sum.inl_ne_inr (show (Sum.inl i : ι ⊕ F.Cut) = Sum.inr c from he)
  | inr d =>
    have hd : d.val = c := Sum.inr.inj he
    exact hc (hd ▸ d.property)

include data in
/-- A retained open refined edge is disjoint from every inactive closed
slit. Any contacts with a later cut occur only at already marked
endpoints of the common refinement. -/
public theorem prefix_openEdge_disjoint_inactiveSlitCarrier (e : E₀) :
    Disjoint (periodicGraphOpenEdge γ₀ p₀ e) (F.inactiveSlitCarrier depth) := by
  refine disjoint_left.mpr ?_
  intro x hx hInactive
  obtain ⟨c,hc⟩ := mem_iUnion.mp hInactive
  obtain ⟨k,hk⟩ := mem_iUnion.mp (data.cover (Sum.inr c.val) ▸ hc)
  let e' := MaterialIntervalSubdivision.retainedEdge j₀ n e
  have hne : e' ≠ ⟨Sum.inr c.val,k⟩ := fun h ↦
    F.prefixArcEmbedding_ne_inactive depth c.val c.property e.1 (congrArg Sigma.fst h)
  exact disjoint_left.mp (data.avoids_other e' ⟨Sum.inr c.val,k⟩ hne) hx hk

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
