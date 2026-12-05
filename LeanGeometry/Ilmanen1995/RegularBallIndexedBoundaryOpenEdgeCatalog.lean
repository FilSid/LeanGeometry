module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalogSections
public import LeanGeometry.Ilmanen1995.RegularBallIndexedBoundaryOpenEdgeCatalogScores
public import LeanGeometry.Ilmanen1995.RegularBallFinalFaces
import all LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog

/-! # The native boundary catalogue with indexed periodic components -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) (chartIndex : ℕ)
  (hChart : F.chart f = materialComplexChart (S.charts chartIndex))
  (hMin : PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val) (F.cuts f))
  {γ : ι → ℝ → M} {a b : ι → ℝ}
  {G : ι → Set M} {n : ι → ℕ}
  {p : ∀ i : ι, Fin (n i+1) → ℝ}
  (graph : MaterialPeriodicSubdivision γ a b G n p)
  (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {z | D.score (owner i) z = 0})
  (hScoreCover : ∀ l, {z | D.score l z = 0} ⊆ ⋃ i : {i // owner i = l}, G i.val)
  {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "O" => Σ i : ι, Fin (n i)
local notation "Edge" => Σ i : O ⊕ MaterialFaceSlitFamily.Cut F, Fin (m i)
local notation "α" => periodicGraphEdgePath γ p
local notation "Γ" => Sum.elim α F.path
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "C" => connectedComponentIn U (Subtype.val (MaterialFaceSlitFamily.representative F f))
local notation "Label" => MaterialFaceSlitFamily.RefinedOpenShoreLabel F α q f
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q f
local notation "ClosedGraph" => (⋃ e : Edge, periodicGraphClosedEdge Γ q e)

include graph hOwner in
private theorem indexed_original_image_subset_graph (e : O) : α e '' I ⊆ D.graph := by
  obtain ⟨H,_,hRead,_⟩ := graph.exists_edge_unitInterval_homeomorphs e
  rintro _ ⟨t,ht,rfl⟩
  have hEdge : α e t ∈ periodicGraphClosedEdge γ p e := hRead ⟨t,ht⟩ ▸ (H ⟨t,ht⟩).property
  have hOwn : α e t ∈ G e.1 := (graph.cover e.1).symm ▸ mem_iUnion.mpr ⟨e.2,hEdge⟩
  exact mem_iUnion.mpr ⟨owner e.1,hOwner e.1 hOwn⟩

include graph hOwner hScoreCover data in
/-- The common refinement of these very same material components and
slits has the full graph and slit carrier. This is an equality for the
given subdivision, independently of how its common marks were chosen. -/
public theorem indexed_common_refinedGraph_eq :
    ClosedGraph = D.graph ∪ ⋃ d : F.Cut, F.path d '' I := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨⟨j,k⟩,hk⟩ := mem_iUnion.mp hx
    have hImage : x ∈ Γ j '' I := (data.cover j).symm ▸ mem_iUnion.mpr ⟨k,hk⟩
    cases j with
    | inl e => exact Or.inl (D.indexed_original_image_subset_graph graph owner hOwner e hImage)
    | inr d => exact Or.inr (mem_iUnion.mpr ⟨d,hImage⟩)
  · intro x hx
    have h : x ∈ ⋃ j, Γ j '' I := by
      rcases hx with h | h
      · have hG := D.indexed_original_carriers_eq_graph owner hOwner hScoreCover
        obtain ⟨i,hi⟩ := mem_iUnion.mp (hG.symm ▸ h)
        obtain ⟨j,hj⟩ := mem_iUnion.mp (graph.cover i ▸ hi)
        let e : O := ⟨i,j⟩
        obtain ⟨H,_,hRead,_⟩ := graph.exists_edge_unitInterval_homeomorphs e
        obtain ⟨t,ht⟩ := H.surjective ⟨x,hj⟩
        exact mem_iUnion.mpr ⟨Sum.inl e,t.val,t.property,
          (hRead t).symm.trans (congrArg Subtype.val ht)⟩
      · obtain ⟨d,hd⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr d,hd⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨k,hk⟩ := mem_iUnion.mp (data.cover j ▸ hj)
    exact mem_iUnion.mpr ⟨⟨j,k⟩,hk⟩

variable [Finite ι]
  [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))]

include hChart hMin graph hOwner hScoreCover data in
/-- On the selected actual final face, the finite labels of the very
same mixed subdivision supply all open-parameter boundary shores.
An original edge needs just one actual incidence, an own slit has
both fixed signs, and other slit or nonincident original labels are
empty. Every nonvertex boundary point has a unique labelled parameter. -/
public theorem exists_indexed_materialBoundaryOpenEdgeCatalog (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target) :
    ∃ (hOpen : IsOpen U) (hOutside : ∀ e : O, Disjoint (α e '' I) U)
      (B : ∀ e : Edge, MaterialOpenEdgeLiftCatalog A
        (fun t : I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e)),
      (∀ (j : Fin (F.cuts f).length) (k : Fin (m (Sum.inr ⟨f,j⟩))) (b : Bool) (t : I°),
        (B ⟨Sum.inr ⟨f,j⟩,k⟩).lift ⟨some b,⟨j,rfl⟩⟩ t =
          F.refinedSlitOpenEdgeLift α data hOpen hOutside f ⟨j,k⟩ b
            (F.refinedSlitParameter α data f ⟨j,k⟩ t)) ∧
      ∀ z : ↥(MaterialCutOpen.boundary A),
        z.val.project.val ∉ periodicGraphVertices Γ q →
        ∃! st : Shore × I°, (B st.1.1).lift st.1.2 st.2 = z.val := by
  classical
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hOutside (e : O) : Disjoint (α e '' I) U :=
    disjoint_left.mpr fun _ hz hU' ↦ hU'.2 (D.indexed_original_image_subset_graph graph owner hOwner e hz)
  have hCatalog (e : Edge) : Nonempty (MaterialOpenEdgeLiftCatalog A
      (fun t : I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e)) := by
    rcases e with ⟨i,k⟩
    cases i with
    | inl e =>
      let P := ∃ x ∈ periodicGraphOpenEdge Γ q ⟨Sum.inl e,k⟩, x ∈ closure C
      let Eq := F.refinedOpenShoreLabelOriginalEquiv α q f e k
      let _ : Subsingleton (Label ⟨Sum.inl e,k⟩) := Eq.injective.subsingleton
      by_cases hI : P
      · have hI' : P := hI
        obtain ⟨x,hx,hxC⟩ := hI
        obtain ⟨t,ht,htX⟩ := (data.interior ⟨Sum.inl e,k⟩).symm ▸ hx
        obtain ⟨L,hL,hProj,hUniq,hBound⟩ := D.exists_indexed_common_originalEdge_germLift_of_incidence owner hOwner hScoreCover graph F data
          hr hC2 f chartIndex hChart hMin e k ⟨t,ht⟩ (htX.symm ▸ hxC)
        exact ⟨MaterialOpenEdgeLiftCatalog.ofUnique (Eq.symm ⟨(),hI'⟩) L hL hProj hBound hUniq⟩
      · let _ : IsEmpty (Label ⟨Sum.inl e,k⟩) := ⟨fun l ↦ hI (Eq l).property⟩
        refine ⟨MaterialOpenEdgeLiftCatalog.ofEmpty ?_⟩
        intro t ht
        have htO : periodicGraphEdgePath Γ q ⟨Sum.inl e,k⟩ t.val ∈
            periodicGraphOpenEdge Γ q ⟨Sum.inl e,k⟩ :=
          data.interior ⟨Sum.inl e,k⟩ ▸ mem_image_of_mem _ t.property
        exact hI ⟨_,htO,closure_mono (show A ⊆ C from sdiff_subset) ht⟩
    | inr c =>
      rcases c with ⟨g,j⟩
      by_cases he : g = f
      · subst g
        exact ⟨(F.refinedSlitOpenEdgeCatalog α data hU hOutside f ⟨j,k⟩).reindex
          (F.refinedOpenShoreLabelSlitEquiv α q f j k)⟩
      · let _ := F.isEmpty_refinedOpenShoreLabel_otherSlit α q f ⟨g,j⟩ he k
        refine ⟨MaterialOpenEdgeLiftCatalog.ofEmpty ?_⟩
        intro t ht
        have htO : periodicGraphEdgePath Γ q ⟨Sum.inr ⟨g,j⟩,k⟩ t.val ∈
            periodicGraphOpenEdge Γ q ⟨Sum.inr ⟨g,j⟩,k⟩ :=
          data.interior ⟨Sum.inr ⟨g,j⟩,k⟩ ▸ mem_image_of_mem _ t.property
        exact disjoint_left.mp (F.disjoint_refinedOpenSlit_closure_otherFinalFace α q f data
          ⟨g,j⟩ he k) htO ht
  let own (j : Fin (F.cuts f).length) (k : Fin (m (Sum.inr ⟨f,j⟩))) :=
    (F.refinedSlitOpenEdgeCatalog α data hU hOutside f ⟨j,k⟩).reindex
      (F.refinedOpenShoreLabelSlitEquiv α q f j k)
  let B (e : Edge) :
      MaterialOpenEdgeLiftCatalog A (fun t : I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e) :=
    match e with
    | ⟨Sum.inl i,k⟩ => Classical.choice (hCatalog ⟨Sum.inl i,k⟩)
    | ⟨Sum.inr ⟨g,j⟩,k⟩ =>
        if he : g = f then (by subst g; exact own j k)
        else Classical.choice (hCatalog ⟨Sum.inr ⟨g,j⟩,k⟩)
  refine ⟨hU,hOutside,B,?_,?_⟩
  · intro j k b t
    have hOwn : B ⟨Sum.inr ⟨f,j⟩,k⟩ = own j k := by simp [B]
    rw [hOwn]
    simp only [own, MaterialOpenEdgeLiftCatalog.reindex, Function.comp_apply,
      MaterialFaceSlitFamily.refinedOpenShoreLabelSlitEquiv, MaterialFaceSlitFamily.refinedSlitOpenEdgeCatalog,
      Equiv.coe_fn_mk]
  intro z hVertex
  let x := z.val.project.val
  have hxGraph : x ∈ ClosedGraph := by
    rcases D.frontier_finalFace_cases hr F f z.property with h | h
    · exact (D.indexed_common_refinedGraph_eq F graph owner hOwner hScoreCover data).symm ▸ Or.inl h.2
    · obtain ⟨j,hj,_⟩ := h.2
      let c : F.Cut := ⟨f,j⟩
      have hxSlit : x ∈ Γ (Sum.inr c) '' I := image_mono Ioo_subset_Icc_self hj
      obtain ⟨k,hk⟩ := mem_iUnion.mp (data.cover (Sum.inr c) ▸ hxSlit)
      exact mem_iUnion.mpr ⟨⟨Sum.inr c,k⟩,hk⟩
  obtain ⟨⟨e,t⟩,ht,hET⟩ := data.existsUnique_openEdgeParameter_of_mem_graph_not_vertex hxGraph hVertex
  obtain ⟨l,hl,hL⟩ := (B e).existsUnique_lift t z.val ht.symm
  refine ⟨(⟨e,l⟩,t),hl,?_⟩
  rintro ⟨⟨g,k⟩,s⟩ hs
  have hGS : (g,s) = (e,t) := hET (g,s)
    (((B g).project_lift k s).symm.trans (congrArg (fun z : MaterialCutOpen A ↦ z.project.val) hs))
  have hG' : g = e := congrArg Prod.fst hGS
  have hs' : s = t := congrArg Prod.snd hGS
  subst g s
  have hKL : k = l := hL k hs
  subst k
  rfl

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
