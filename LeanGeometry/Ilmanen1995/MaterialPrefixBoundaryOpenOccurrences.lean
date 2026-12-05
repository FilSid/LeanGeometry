module

public import LeanGeometry.Ilmanen1995.RegularBallRetainedBoundary

/-! # Exact oriented open shore occurrences throughout a material slit prefix -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M ι J : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (depth : ConnectedComponents ↥U → ℕ)
  {n : ι ⊕ F.Cut → ℕ}

local notation "E" => Σ i : ι ⊕ MaterialFaceSlitFamily.Cut F, Fin (n i)
local notation "j₀" => MaterialFaceSlitFamily.prefixArcEmbedding F (ι := ι) depth
local notation "E₀" => Σ i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth, Fin (n (j₀ i))
local notation "r₀" => MaterialIntervalSubdivision.retainedEdge j₀ n

/-- The original labels and precisely the active slit labels of a full
oriented shore family. Each retained shore keeps its original label. -/
public abbrev RetainedBoundaryShore (edge : J → E) := {s : J // edge s ∈ range r₀}

variable (α : ι → ℝ → M) {marks : Set M}
  {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "Γ" => Sum.elim α F.path
local notation "γ₀" => MaterialFaceSlitFamily.prefixArcs F depth α
local notation "p₀" => fun i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth ↦ p (j₀ i)
local notation "G" => (⋃ i, α i '' I) ∪ MaterialFaceSlitFamily.prefixSlitCarrier F depth

include data in
/-- Every closed parameter of a retained edge lies on the active graph. -/
public theorem fullEdgePath_mem_selectedCarrier_of_retained {e : E}
    (he : e ∈ range r₀) (t : I) : periodicGraphEdgePath Γ p e t.val ∈ G := by
  obtain ⟨k,rfl⟩ := he
  rw [← F.prefix_closedGraph_eq depth α data]
  refine mem_iUnion.mpr ⟨k,?_⟩
  rw [← (F.restrict_commonSubdivision_prefix depth α data).carrier k]
  exact mem_image_of_mem _ t.property

include data in
/-- A full open edge can meet the active closed graph only if that same
edge is retained. All endpoint contacts are excluded by the open parameter. -/
public theorem retained_of_fullOpenEdgePath_mem_selectedCarrier (e : E) (t : I°)
    (ht : periodicGraphEdgePath Γ p e t.val ∈ G) : e ∈ range r₀ := by
  rw [← F.prefix_closedGraph_eq depth α data] at ht
  obtain ⟨k,hk⟩ := mem_iUnion.mp ht
  refine ⟨k,?_⟩
  by_contra hne
  have hOpen : periodicGraphEdgePath Γ p e t.val ∈ periodicGraphOpenEdge Γ p e :=
    data.interior e ▸ mem_image_of_mem _ t.property
  exact disjoint_left.mp (data.avoids_other e (r₀ k) (Ne.symm hne)) hOpen hk

local notation "A" => MaterialFaceSlitFamily.prefixFace F f (depth f)
local notation "B" => MaterialFaceSlitFamily.finalFace F f

include data in
/-- At every open parameter of a retained edge the prefix and final faces
have exactly the same material germ. -/
public theorem eventuallyEq_prefixFace_finalFace_at_retained_openParameter
    [Finite (ConnectedComponents ↥U)] {e : E} (he : e ∈ range r₀) (t : I°) :
    A =ᶠ[𝓝 (periodicGraphEdgePath Γ p e t.val)] B := by
  obtain ⟨k,rfl⟩ := he
  let W := (F.inactiveSlitCarrier depth)ᶜ
  have hOpen : periodicGraphEdgePath Γ p (r₀ k) t.val ∈ periodicGraphOpenEdge γ₀ p₀ k :=
    (F.restrict_commonSubdivision_prefix depth α data).interior k ▸ mem_image_of_mem _ t.property
  have hW : periodicGraphEdgePath Γ p (r₀ k) t.val ∈ W :=
    disjoint_left.mp (F.prefix_openEdge_disjoint_inactiveSlitCarrier depth α data k) hOpen
  filter_upwards [(F.isClosed_inactiveSlitCarrier depth).isOpen_compl.mem_nhds hW] with y hy
  have eq := F.compl_inactiveSlitCarrier_inter_prefixFace_eq_finalFace depth f
  exact propext ⟨fun h ↦ (show y ∈ W ∩ B from eq ▸ ⟨hy,h⟩).2,
    fun h ↦ (show y ∈ W ∩ A from eq.symm ▸ ⟨hy,h⟩).2⟩

variable (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier depth))
  (edge : J → (Σ i : ι ⊕ F.Cut, Fin (n i)))
  (lift : J → Icc (0 : ℝ) 1 → ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (hRead : ∀ s t, (lift s t).val.project.val = periodicGraphEdgePath (Sum.elim α F.path) p (edge s) t.val)

local notation "Shore₀" => MaterialFaceSlitFamily.RetainedBoundaryShore F depth edge
local notation "closedParam" => fun t : I° ↦ (Subtype.mk (Subtype.val t) (Ioo_subset_Icc_self (Subtype.property t)) : I)

/-- Retain the actual closed shore as a family of finer visits on which
the native boundary comparison map is defined. -/
@[expose] public def retainedBoundaryFineShore (s : Shore₀) (t : I) :
    {w : ↥(MaterialCutOpen.boundary B) // w.val.project.val ∈ G} := by
  refine ⟨lift s.val t,?_⟩
  rw [hRead s.val t]
  exact F.fullEdgePath_mem_selectedCarrier_of_retained depth α data s.property t

/-- The oriented prefix shore is the actual retained final lift followed
by the native comparison. No orientation or normalized parameter changes. -/
@[expose] public def retainedBoundaryShoreLift (s : Shore₀) (t : I) :
    ↥(MaterialCutOpen.boundary A) := by
  exact P.map (F.retainedBoundaryFineShore f depth α data edge lift hRead s t)

include data in
public theorem continuous_retainedBoundaryShoreLift
    (hLift : ∀ s, Continuous (lift s)) (s : Shore₀) :
    Continuous (F.retainedBoundaryShoreLift f depth α data P edge lift hRead s) :=
  P.isQuotientMap.continuous.comp ((hLift s.val).subtype_mk _)

include data in
public theorem retainedBoundaryShoreLift_project (s : Shore₀) (t : I) :
    (F.retainedBoundaryShoreLift f depth α data P edge lift hRead s t).val.project.val =
      periodicGraphEdgePath Γ p (edge s.val) t.val :=
  (P.project_map (F.retainedBoundaryFineShore f depth α data edge lift hRead s t)).trans (hRead s.val t)

include data in
/-- Over every physical nonvertex of the actual prefix boundary, exactly
one retained oriented shore at exactly one open parameter gives the visit. -/
public theorem existsUnique_retainedBoundaryShoreLift_of_nonvertex
    [Finite (ConnectedComponents ↥U)]
    (hFull : ∀ z : ↥(MaterialCutOpen.boundary B), z.val.project.val ∉ periodicGraphVertices Γ p →
      ∃! st : J × I°, lift st.1 (closedParam st.2) = z)
    (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∉ periodicGraphVertices γ₀ p₀) :
    ∃! st : Shore₀ × I°,
      F.retainedBoundaryShoreLift f depth α data P edge lift hRead st.1 (closedParam st.2) = z := by
  obtain ⟨w,hw⟩ := P.isQuotientMap.surjective z
  have hwz : w.val.val.project.val = z.val.project.val := by
    rw [← P.project_map w,hw]
  have hWV : w.val.val.project.val ∉ periodicGraphVertices Γ p := by
    intro h
    apply hz
    rw [← hwz,F.prefix_vertices_eq depth α data]
    exact ⟨h,w.property⟩
  obtain ⟨⟨s,t⟩,hst,hUnique⟩ := hFull w.val hWV
  have hPhys : periodicGraphEdgePath Γ p (edge s) t.val = w.val.val.project.val :=
    (hRead s (closedParam t)).symm.trans (congrArg (fun v : ↥(MaterialCutOpen.boundary B) ↦
      v.val.project.val) hst)
  have hs : edge s ∈ range r₀ :=
    F.retained_of_fullOpenEdgePath_mem_selectedCarrier depth α data (edge s) t (hPhys.symm ▸ w.property)
  refine ⟨(⟨s,hs⟩,t),?_,?_⟩
  · exact (congrArg P.map (Subtype.ext hst)).trans hw
  · rintro ⟨s',t'⟩ he
    let w' := F.retainedBoundaryFineShore f depth α data edge lift hRead s' (closedParam t')
    have hSame := F.eventuallyEq_prefixFace_finalFace_at_retained_openParameter f depth α data
      s'.property t'
    have hSame' : A =ᶠ[𝓝 w'.val.val.project.val] B :=
      (hRead s'.val (closedParam t')).symm ▸ hSame
    have he' : w' = w := (P.eq_iff_of_eventuallyEq w' w hSame').mp (he.trans hw.symm)
    have hFullEq : (s'.val,t') = (s,t) := hUnique (s'.val,t') (congrArg Subtype.val he')
    have ht : t' = t := congrArg Prod.snd hFullEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hFullEq)) ht

include data in
/-- The interior of a transported shore projects to a nonvertex, using
the unchanged physical marks of the restricted subdivision. -/
public theorem retainedBoundaryShoreLift_open_not_vertex (s : Shore₀) (t : I°) :
    (F.retainedBoundaryShoreLift f depth α data P edge lift hRead s (closedParam t)).val.project.val ∉
      periodicGraphVertices γ₀ p₀ := by
  obtain ⟨k,hk⟩ := s.property
  rw [F.retainedBoundaryShoreLift_project f depth α data P edge lift hRead s (closedParam t),← hk]
  let c := F.restrict_commonSubdivision_prefix depth α data
  have hx : periodicGraphEdgePath Γ p (r₀ k) t.val ∈ periodicGraphOpenEdge γ₀ p₀ k :=
    c.interior k ▸ mem_image_of_mem _ t.property
  exact disjoint_left.mp (c.openEdge_disjoint_vertices k) hx

/-- The native comparison identifies the open part of the prefix boundary
with exactly its retained oriented labels and normalized open parameters. -/
@[expose] public noncomputable def retainedBoundaryOpenOccurrenceEquiv
    [Finite (ConnectedComponents ↥U)]
    (hFull : ∀ z : ↥(MaterialCutOpen.boundary B), z.val.project.val ∉ periodicGraphVertices Γ p →
      ∃! st : J × I°, lift st.1 (closedParam st.2) = z) :
    Shore₀ × I° ≃ {z : ↥(MaterialCutOpen.boundary A) //
      z.val.project.val ∉ periodicGraphVertices γ₀ p₀} :=
  Equiv.ofBijective
    (fun st ↦ ⟨F.retainedBoundaryShoreLift f depth α data P edge lift hRead st.1 (closedParam st.2),
      F.retainedBoundaryShoreLift_open_not_vertex f depth α data P edge lift hRead st.1 st.2⟩) <| by
    constructor
    · intro v w h
      have hv := F.retainedBoundaryShoreLift_open_not_vertex f depth α data P edge lift hRead v.1 v.2
      obtain ⟨p,_,hUnique⟩ := F.existsUnique_retainedBoundaryShoreLift_of_nonvertex
        f depth α data P edge lift hRead hFull _ hv
      exact (hUnique v rfl).trans (hUnique w (congrArg Subtype.val h.symm)).symm
    · rintro ⟨z,hz⟩
      obtain ⟨st,hst,_⟩ := F.existsUnique_retainedBoundaryShoreLift_of_nonvertex
        f depth α data P edge lift hRead hFull z hz
      exact ⟨st,Subtype.ext hst⟩

include data in
/-- Each physical prefix endpoint is the corresponding endpoint of its
retained edge, with the original orientation flag. -/
public theorem retainedBoundaryShoreLift_endpoint_project (s : Shore₀) (b : Bool)
    (k : E₀) (hk : r₀ k = edge s.val) :
    (F.retainedBoundaryShoreLift f depth α data P edge lift hRead s (if b then 1 else 0)).val.project.val =
      periodicEdgeEndpoint γ₀ p₀ (k,b) := by
  rw [F.retainedBoundaryShoreLift_project f depth α data P edge lift hRead,← hk]
  let c := F.restrict_commonSubdivision_prefix depth α data
  cases b
  · exact (c.ends k).1
  · exact (c.ends k).2

include data in
/-- Closed shore endpoints project to actual vertices of the restricted
subdivision. -/
public theorem retainedBoundaryShoreLift_endpoint_mem_vertices (s : Shore₀) (b : Bool) :
    (F.retainedBoundaryShoreLift f depth α data P edge lift hRead s (if b then 1 else 0)).val.project.val ∈
      periodicGraphVertices γ₀ p₀ := by
  obtain ⟨k,hk⟩ := s.property
  exact ⟨(k,b),(F.retainedBoundaryShoreLift_endpoint_project f depth α data P edge lift hRead s b k hk).symm⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
