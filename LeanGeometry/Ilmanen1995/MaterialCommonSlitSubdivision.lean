module

public import LeanGeometry.Ilmanen1995.CommonSlitSubdivision
public import LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges

/-! # Common refinement of the actual material graph and all face slits -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

/-- All physical slits and original material arcs are split at one
shared set of marks. An endpoint of a slit in any selected face is
retained on every old arc or other slit containing it. -/
public theorem MaterialFaceSlitFamily.exists_common_originalAndSlitSubdivision
    {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] {U : Set M}
    [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U)
    (α : ι → ℝ → M) (hαC : ∀ i, ContinuousOn (α i) I) (hαI : ∀ i, InjOn (α i) I)
    (hαOutside : ∀ i, Disjoint (α i '' I) U)
    (hαContact : ∀ i j, i ≠ j → α i '' I ∩ α j '' I ⊆ materialIntervalEndpointSet α) :
    let Γ := Sum.elim α F.path
    ∃ (n : ι ⊕ F.Cut → ℕ) (p : ∀ i, Fin (n i+1) → ℝ),
      MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) n p := by
  intro Γ
  have hMark : F.endpoints ⊆ materialIntervalEndpointSet Γ := by
    rintro _ ⟨⟨d,s⟩,rfl⟩
    cases s
    · exact Or.inl ⟨Sum.inr d,rfl⟩
    · exact Or.inr ⟨Sum.inr d,rfl⟩
  have hOldMark : materialIntervalEndpointSet α ⊆ materialIntervalEndpointSet Γ := by
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact Or.inl ⟨Sum.inl i,rfl⟩
    · exact Or.inr ⟨Sum.inl i,rfl⟩
  have hMix (i : ι) (d : F.Cut) :
      α i '' I ∩ F.path d '' I ⊆ materialIntervalEndpointSet Γ := by
    rintro x ⟨hOld,t,ht,rfl⟩
    by_cases h0 : t = 0
    · exact Or.inl ⟨Sum.inr d,congrArg (F.path d) h0.symm⟩
    by_cases h1 : t = 1
    · exact Or.inr ⟨Sum.inr d,congrArg (F.path d) h1.symm⟩
    have hInside : F.path d t ∈ U := connectedComponentIn_subset U _
      (F.open_path_subset_face d ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩,rfl⟩)
    exact (disjoint_left.mp (hαOutside i) hOld hInside).elim
  refine exists_endpointMarked_materialIntervalSubdivision Γ ?_ ?_ ?_
  · rintro (i|d)
    · exact hαC i
    · exact continuousOn_iff_continuous_domRestrict.mpr (F.embedding d.1 d.2).continuous
  · rintro (i|d)
    · exact hαI i
    · intro s hs t ht he
      exact congrArg Subtype.val ((F.embedding d.1 d.2).injective
        (show F.path d ((⟨s,hs⟩ : I).val) = F.path d ((⟨t,ht⟩ : I).val) from he))
  · rintro (i|d) (j|e) hne
    · exact (hαContact i j (fun h ↦ hne (congrArg Sum.inl h))).trans hOldMark
    · exact hMix i e
    · exact (inter_comm _ _).symm ▸ hMix j d
    · exact (F.inter_closed_paths_subset_endpoints (fun h ↦ hne (congrArg Sum.inr h))).trans hMark

/-- The graph already obtained from the coordinate circles and fixed
boundary curves can be refined together with all actual material
crosscuts. The result retains the exact graph and slit union and uses
a single physical mark set across every old edge and every face. -/
public theorem MaterialFaceSlitFamily.exists_common_periodicGraphAndSlitSubdivision
    {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] {U : Set M}
    [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U)
    {γ : ι → ℝ → M} {a b : ι → ℝ} {B : ι → Set M} {n : ι → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b B n p)
    (hOutside : ∀ i, Disjoint (B i) U) :
    let A := (Σ i, Fin (n i)) ⊕ F.Cut
    let Γ := Sum.elim (periodicGraphEdgePath γ p) F.path
    ∃ (m : A → ℕ) (q : ∀ i, Fin (m i+1) → ℝ),
      MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
      (⋃ d : Σ i, Fin (m i), periodicGraphClosedEdge Γ q d) =
        (⋃ i, B i) ∪ ⋃ d : F.Cut, F.path d '' I := by
  intro A Γ
  let α := periodicGraphEdgePath γ p
  have hUnit (d : Σ i, Fin (n i)) :
      IsEmbedding (fun t : I ↦ α d t.val) ∧ α d '' I = periodicGraphClosedEdge γ p d := by
    obtain ⟨E,_,hE,_⟩ := graph.exists_edge_unitInterval_homeomorphs d
    have hRead : (fun t : I ↦ α d t.val) = Subtype.val ∘ E := funext fun t ↦ (hE t).symm
    refine ⟨hRead ▸ ?_,?_⟩
    · exact IsEmbedding.subtypeVal.comp E.isEmbedding
    · ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        have he : (E ⟨t,ht⟩).val = α d t := hE ⟨t,ht⟩
        exact he ▸ (E ⟨t,ht⟩).property
      · intro hx
        obtain ⟨t,ht⟩ := E.surjective ⟨x,hx⟩
        exact ⟨t.val,t.property,(hE t).symm.trans (congrArg Subtype.val ht)⟩
  have hSub (d : Σ i, Fin (n i)) : periodicGraphClosedEdge γ p d ⊆ B d.1 := by
    rw [graph.cover d.1]
    exact subset_iUnion (fun j ↦ periodicGraphClosedEdge γ p ⟨d.1,j⟩) d.2
  have hOld (d : Σ i, Fin (n i)) : Disjoint (α d '' I) U := by
    rw [(hUnit d).2]
    exact (hOutside d.1).mono_left (hSub d)
  have hContact (d e : Σ i, Fin (n i)) (hne : d ≠ e) :
      α d '' I ∩ α e '' I ⊆ materialIntervalEndpointSet α := by
    rw [(hUnit d).2,(hUnit e).2,graph.meet d e hne]
    intro x hx
    rcases mem_insert_iff.mp hx.1 with rfl | hx'
    · exact Or.inl ⟨d,lineMap_apply_zero _ _ |> congrArg (γ d.1)⟩
    · rw [mem_singleton_iff] at hx'
      subst x
      exact Or.inr ⟨d,lineMap_apply_one _ _ |> congrArg (γ d.1)⟩
  have hCont (d : Σ i, Fin (n i)) : ContinuousOn (α d) I :=
    continuousOn_iff_continuous_domRestrict.mpr (hUnit d).1.continuous
  have hInj (d : Σ i, Fin (n i)) : InjOn (α d) I := by
    intro s hs t ht he
    exact congrArg Subtype.val ((hUnit d).1.injective
      (show α d ((⟨s,hs⟩ : I).val) = α d ((⟨t,ht⟩ : I).val) from he))
  obtain ⟨m,q,data⟩ := F.exists_common_originalAndSlitSubdivision α hCont hInj hOld hContact
  refine ⟨m,q,data,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨⟨d,j⟩,hj⟩ := mem_iUnion.mp hx
    have hImage : x ∈ Γ d '' I := (data.cover d).symm ▸ mem_iUnion.mpr ⟨j,hj⟩
    cases d with
    | inl d => exact Or.inl (mem_iUnion.mpr ⟨d.1,hSub d ((hUnit d).2 ▸ hImage)⟩)
    | inr d => exact Or.inr (mem_iUnion.mpr ⟨d,hImage⟩)
  · rintro (h | h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have hi' : x ∈ ⋃ j : Fin (n i), periodicGraphClosedEdge γ p ⟨i,j⟩ := graph.cover i ▸ hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi'
      let d : Σ i, Fin (n i) := ⟨i,j⟩
      have hx' : x ∈ Γ (Sum.inl d) '' I := (hUnit d).2.symm ▸ hj
      obtain ⟨k,hk⟩ := mem_iUnion.mp (data.cover (Sum.inl d) ▸ hx')
      exact mem_iUnion.mpr ⟨⟨Sum.inl d,k⟩,hk⟩
    · obtain ⟨d,hd⟩ := mem_iUnion.mp h
      have hx' : x ∈ Γ (Sum.inr d) '' I := hd
      obtain ⟨k,hk⟩ := mem_iUnion.mp (data.cover (Sum.inr d) ▸ hx')
      exact mem_iUnion.mpr ⟨⟨Sum.inr d,k⟩,hk⟩

/-- The two physical occurrences of any refined edge have exactly
opposite unit parameters and the actual common material endpoints.
This applies to the original graph edges and to all refined slits. -/
public theorem MaterialIntervalSubdivision.opposite_edge_occurrences
    {ι M : Type*} [TopologicalSpace M] {γ : ι → ℝ → M} {V : Set M}
    {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision γ V n p)
    (d : Σ i, Fin (n i)) :
    let path (e : Σ i, Fin (n i)) (t : unitInterval) := periodicGraphEdgePath γ p e t.val
    let start := periodicEdgeEndpoint γ p (d,false)
    let finish := periodicEdgeEndpoint γ p (d,true)
    slitDirectedEdgePath path (d,false) 0 = start ∧
      slitDirectedEdgePath path (d,false) 1 = finish ∧
      slitDirectedEdgePath path (d,true) 0 = finish ∧
      slitDirectedEdgePath path (d,true) 1 = start ∧
      ∀ t : unitInterval, slitDirectedEdgePath path (d,true) t =
        slitDirectedEdgePath path (d,false) (unitInterval.symm t) := by
  intro path start finish
  refine ⟨(data.ends d).1,(data.ends d).2,?_,?_,?_⟩
  · change path d (unitInterval.symm 0) = finish
    rw [unitInterval.symm_zero]
    exact (data.ends d).2
  · change path d (unitInterval.symm 1) = start
    rw [unitInterval.symm_one]
    exact (data.ends d).1
  · intro t
    exact slitDirectedEdgePath_reverse path (d,false) t

end LeanGeometry.Ilmanen1995
