module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryFromOpenShores
public import LeanGeometry.Ilmanen1995.RegularBallIndexedBoundaryOpenEdgeCatalog
public import LeanGeometry.Ilmanen1995.RegularBallInternalVertexCatalog
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexCatalogExistence
public import LeanGeometry.Ilmanen1995.RegularBallCrossingVertexCatalog
public import LeanGeometry.Ilmanen1995.RegularBallMarkedVertexCatalog
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels

/-! # The cut-open boundary with component-indexed original periodic carriers -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

private theorem tendsto_materialPathEndpoint {X J : Type*} [TopologicalSpace X]
    {g : J → ℝ → X} {mark : Set X} {k : J → ℕ} {a : ∀ i, Fin (k i + 1) → ℝ}
    (s : MaterialIntervalSubdivision g mark k a) (e : (Σ i, Fin (k i)) × Bool) :
    Tendsto (slitDirectedEdgePath (materialSlitEdgePath g a) e ∘ MaterialCutOpen.openUnitParam)
      N₀ (𝓝 (periodicEdgeEndpoint g a e)) := by
  have hParam : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : I)) := by
    rw [nhds_induced, tendsto_comap_iff]
    exact tendsto_comap
  rw [← s.directedPath_start e]
  exact ((s.directedPath_embedding e).continuous.tendsto (0 : I)).comp hParam

variable {M E ι : Type*} [Finite ι] [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
  {γ : ι → ℝ → M} {a b : ι → ℝ}
  {G : ι → Set M} {n : ι → ℕ}
  {p : ∀ i : ι, Fin (n i + 1) → ℝ}
  (graph : MaterialPeriodicSubdivision γ a b G n p)
  (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {x | D.score (owner i) x = 0})
  (hScoreCover : ∀ l, {x | D.score l x = 0} ⊆ ⋃ i : {i : ι // owner i = l}, G i.val)
  {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i + 1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "O" => Σ i : ι, Fin (n i)
local notation "Edge" => Σ i : O ⊕ MaterialFaceSlitFamily.Cut F, Fin (m i)
local notation "α" => periodicGraphEdgePath γ p
local notation "Γ" => Sum.elim α F.path
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q f
local notation "Vertices" => periodicGraphVertices Γ q
set_option quotPrecheck false in
local notation "Boundary" => ↥(MaterialCutOpen.boundary A)

variable [T2Space M]
  [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))]

include j hCharts hMin graph owner hOwner hScoreCover data in
set_option maxHeartbeats 1000000 in
/-- The common physical subdivision of an actual final material face
determines its oriented occurrence boundary. The point over each parameter
projects to the very same normalized material path, with the direction
chosen by the intrinsic endpoint pairing. -/
public theorem exists_indexed_materialBoundaryOccurrence (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (hOld : (⋃ k : O, α k '' Icc (0 : ℝ) 1) = D.graph)
    (hCarrier : (⋃ e : Edge, periodicGraphClosedEdge Γ q e) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1)
    (hMarks : F.endpoints ⊆ V) :
    ∃ (count : ℕ) (index : Fin count ≃ Shore) (start : Fin count → Bool)
      (next : Equiv.Perm (Fin count)) (H : SlitBoundaryOccurrence next ≃ₜ Boundary),
      ∀ (i : Fin count) (t : I), (H (slitBoundaryPoint next i t)).val.project.val =
        slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1, start i) t := by
  classical
  obtain ⟨hU, hOutside, C, hSign, hOpen⟩ := D.exists_indexed_materialBoundaryOpenEdgeCatalog F f (j f)
    (hCharts f) (hMin f) graph owner hOwner hScoreCover data hr hC2
  let v (u : Shore) := (C u.1).lift u.2
  let ep (u : Shore × Bool) := periodicEdgeEndpoint Γ q (u.1.1, u.2)
  let out (u : Shore × Bool) (t : I°) := v u.1 (materialShoreOutgoingParam u.2 t)
  have hPhysical (u : Shore × Bool) :
      Tendsto (fun t ↦ (out u t).project.val) N₀ (𝓝 (ep u)) := by
    convert tendsto_materialPathEndpoint data (u.1.1,u.2) using 1
    ext t
    change ((C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)).project.val = _
    rw [(C u.1.1).project_lift]
    change materialSlitEdgePath Γ q u.1.1 (MaterialCutOpen.openUnitParam
      (materialShoreOutgoingParam u.2 t)) = _
    cases u.2 <;> simp [slitDirectedEdgePath]
  let : NeBot N₀ := materialShoreOutgoingFilter_neBot
  have hProj (u : Shore × Bool) (z : MaterialCutOpen A) (hz : Tendsto (out u) N₀ (𝓝 z)) :
      z.project.val = ep u := by
    have hC : Continuous (fun p : MaterialCutOpen A ↦ p.project.val) :=
      continuous_subtype_val.comp MaterialCutOpen.continuous_project
    exact tendsto_nhds_unique ((hC.tendsto _).comp hz) (hPhysical u)
  have hFront (u : Shore × Bool) : ep u ∈ frontier A :=
    isClosed_frontier.mem_of_tendsto (hPhysical u)
      (Eventually.of_forall fun t ↦ (C u.1.1).boundary_lift u.1.2 (materialShoreOutgoingParam u.2 t))
  have hAway (s : Shore) (t : I°) : (v s t).project.val ∉ Vertices := by
    change ((C s.1).lift s.2 t).project.val ∉ Vertices
    rw [(C s.1).project_lift]
    exact fun hV ↦ disjoint_left.mp (data.openEdge_disjoint_vertices s.1)
      (data.interior s.1 ▸ mem_image_of_mem _ t.property) hV
  have hLocal (x : ↥(closure A)) : ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι) := by
    obtain ⟨ι,_,hB⟩ := D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
    exact ⟨ι,hB⟩
  have hAt (x : M) (hx : x ∈ frontier A) (hxV : x ∈ Vertices) :
      (∀ u : Shore × Bool, ep u = x → ∃ z : Boundary, Tendsto (out u) N₀ (𝓝 z.val)) ∧
      (∀ z : Boundary, z.val.project.val = x → Nonempty (Bool ≃
        {u : Shore × Bool // ep u = x ∧ Tendsto (out u) N₀ (𝓝 z.val)})) := by
    rcases D.frontier_finalFace_cases hr F f hx with ⟨hxC,hGraph⟩ | ⟨hxC,_,_⟩
    · rcases D.active_scores_of_mem_face_frontier hr hxC with ⟨i,hi,hOnly⟩ | ⟨i,k,hik,hi,hk,_⟩
      · by_cases hNo : x ∈ F.closedFaceSlits f
        · obtain ⟨cut,τ,hτ,hxCut⟩ := mem_iUnion.mp hNo
          have hEnd : τ = 0 ∨ τ = 1 := by
            by_contra! ht
            have hxU := connectedComponentIn_subset U _ (F.open_path_subset_face ⟨f,cut⟩
              ⟨τ,⟨lt_of_le_of_ne hτ.1 ht.1.symm,lt_of_le_of_ne hτ.2 ht.2⟩,hxCut⟩)
            exact hxU.2 hGraph
          let D₀ := (F.cuts f)[cut.val]
          have hAttach : ∃ z w : ℂ,
              ((z,w) = D₀ ∨ (w,z) = D₀) ∧ (F.chart f).symm z = x := by
            rcases hEnd with rfl | rfl
            · exact ⟨D₀.1,D₀.2,Or.inl (Prod.eta _),by simpa [MaterialFaceSlitFamily.path,D₀] using hxCut⟩
            · exact ⟨D₀.2,D₀.1,Or.inr (Prod.eta _),by simpa [MaterialFaceSlitFamily.path,D₀] using hxCut⟩
          obtain ⟨z,w,hDir,hz⟩ := hAttach
          have hMark : x ∈ V := by
            apply hMarks
            rcases hEnd with h0 | h1
            · exact ⟨(⟨f,cut⟩,false),by simpa [h0] using hxCut⟩
            · exact ⟨(⟨f,cut⟩,true),by simpa [h1] using hxCut⟩
          have hAtMark (b : Boundary) (hb : b.val.project.val = x) :=
            D.exists_marked_vertex_catalog_limits hr hC2 F j hCharts hMin f cut hDir
              (hz.symm ▸ hGraph) data hOld hCarrier (hz.symm ▸ hMark) C b.val (hb.trans hz.symm)
          obtain ⟨b,hb⟩ := MaterialCutOpen.surjective_projectBoundary
            (MaterialCutOpen.surjective_project hLocal) ⟨x,hx⟩
          have hb' : b.val.project.val = x := congrArg Subtype.val hb
          refine ⟨?_,fun b₁ hb₁ ↦ by simpa only [hz] using (hAtMark b₁ hb₁).2⟩
          intro u hu
          obtain ⟨z',hz',h⟩ := (hAtMark b hb').1 u (hu.trans hz.symm)
          refine ⟨⟨z',?_⟩,h⟩
          change z'.project.val ∈ frontier A
          rwa [hz',hz]
        · refine ⟨?_,?_⟩
          · intro u hu
            obtain ⟨z,_,hZ,_⟩ := D.exists_unmarked_vertex_catalog_corner F f data hr (j f)
              (hCharts f) i (hC2 i (j f)) (frontier_subset_closure hxC) hi hOnly hNo hOld hxV C
            exact ⟨z,hZ u hu⟩
          · intro z hz
            exact D.exists_unmarked_vertex_catalog_limits F f data hr (j f) (hCharts f) i
              (hC2 i (j f)) (frontier_subset_closure hxC) hi hOnly hNo hOld hxV C z hz |>.2
      · obtain ⟨P⟩ := D.exists_finalCrossingPatch hr F j hCharts hMin
          (by decide : (2 : ℕ∞ω) ≠ 0) hC2 hik hi hk
        refine ⟨?_,?_⟩
        · intro u hu
          obtain ⟨z,_,h⟩ := P.exists_catalogShore_boundaryLimit_at_crossing α data f C u hu
          exact ⟨z,h⟩
        · intro z hz
          exact P.exists_crossing_catalogShore_limitFiber_equiv α data f C hCarrier hxV z hz
    · have hxU := connectedComponentIn_subset U _ hxC
      refine ⟨fun u hu ↦ F.exists_internalVertexCatalogPortLimit α data f hU hOutside C hSign
        hMarks u ?_, fun z hz ↦ by
          simpa only [hz] using F.exists_internalVertexCatalogLimitEquiv α data f hU hOutside C hSign
            hMarks z (hz.symm ▸ hxU) (hz.symm ▸ hxV)⟩
      change ep u ∈ U
      rwa [hu]
  have hLimits (u : Shore × Bool) : ∃ z : Boundary, z.val.project.val ∈ Vertices ∧
      Tendsto (out u) N₀ (𝓝 z.val) := by
    obtain ⟨z,h⟩ := (hAt (ep u) (hFront u) (mem_range_self _)).1 u rfl
    exact ⟨z,hProj u z.val h ▸ mem_range_self _,h⟩
  have hCorner (z : Boundary) (hz : z.val.project.val ∈ Vertices) :
      Nonempty (Bool ≃ {u : Shore × Bool // Tendsto (out u) N₀ (𝓝 z.val)}) := by
    obtain ⟨e⟩ := (hAt z.val.project.val z.property hz).2 z rfl
    exact ⟨e.trans (Equiv.subtypeEquivRight fun u ↦ ⟨And.right,fun hu ↦ ⟨(hProj u z.val hu).symm,hu⟩⟩)⟩
  obtain ⟨corner,count,index,start,next,H,hLim,hStart,hEnd,hRead⟩ :=
    exists_boundaryOccurrenceHomeomorph_of_open_shore_fibers v (fun s ↦ (C s.1).continuous_lift s.2)
      (fun s ↦ (C s.1).boundary_lift s.2) hLocal hAway hLimits hCorner hOpen
  refine ⟨count,index,start,next,H,fun i t ↦ ?_⟩
  by_cases ht₀ : t = 0
  · subst t
    rw [hStart,hProj _ _ (hLim _)]
    exact (data.directedPath_start _).symm
  by_cases ht₁ : t = 1
  · subst t
    rw [hEnd,hProj _ _ (hLim _)]
    have he := data.directedPath_start ((index i).1,!start i)
    cases hs : start i <;> simpa [hs,slitDirectedEdgePath] using he.symm
  let t' : I° := ⟨t.val, lt_of_le_of_ne t.property.1
    (fun h ↦ ht₀ (Subtype.ext h.symm)), lt_of_le_of_ne t.property.2 (fun h ↦ ht₁ (Subtype.ext h))⟩
  change (H (slitBoundaryPoint next i (MaterialCutOpen.openUnitParam t'))).val.project.val = _
  rw [hRead]
  change ((C (index i).1).lift (index i).2 _).project.val = _
  rw [(C (index i).1).project_lift]
  cases hs : start i <;> rfl

include graph in
omit [T2Space M] [Finite ι] [ChartedSpace Plane M] [MeasurableSpace M] [FiniteDimensional ℝ E]
  [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))] in
private theorem original_normalized_paths_eq_carriers : (⋃ k : O, α k '' Icc (0 : ℝ) 1) = ⋃ i, G i := by
  have hEdge (e : O) : α e '' Icc (0 : ℝ) 1 = periodicGraphClosedEdge γ p e := by
    obtain ⟨H,_,hH,_⟩ := graph.exists_edge_unitInterval_homeomorphs e
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact hH ⟨t,ht⟩ ▸ (H ⟨t,ht⟩).property
    · intro hx
      obtain ⟨t,ht⟩ := H.surjective ⟨x,hx⟩
      exact ⟨t.val,t.property,(hH t).symm.trans (congrArg Subtype.val ht)⟩
  simp_rw [hEdge]
  rw [iUnion_sigma]
  exact iUnion_congr fun i ↦ (graph.cover i).symm

include j hCharts hMin graph owner hOwner hScoreCover in
/-- All selected final faces use the same physical refinement of the original
periodic carriers and material crosscuts. Each actual cut-open boundary has
an oriented parametrization that projects to its prescribed closed edges. -/
public theorem exists_indexed_commonMaterialBoundaryOccurrences (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target) :
    ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i + 1) → ℝ),
      MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
      (⋃ e : Σ i, Fin (m i), periodicGraphClosedEdge Γ q e) =
        (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
      ∀ g : ConnectedComponents ↥U,
      ∃ (count : ℕ) (index : Fin count ≃ MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q g)
        (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
        (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace g))),
        ∀ (i : Fin count) (t : I), (H (slitBoundaryPoint next i t)).val.project.val =
          slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1, start i) t := by
  have hAll : (⋃ i, G i) = D.graph :=
    D.indexed_original_carriers_eq_graph owner hOwner hScoreCover
  have hOutside (i : ι) : Disjoint (G i) U :=
    disjoint_left.mpr fun x hx hu ↦ hu.2 (hAll ▸ mem_iUnion.mpr ⟨i,hx⟩)
  obtain ⟨m,q,data,hCarrier⟩ := F.exists_common_periodicGraphAndSlitSubdivision graph hOutside
  have hCarrier' : (⋃ e : Σ i, Fin (m i), periodicGraphClosedEdge Γ q e) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1 := by
    exact hCarrier.trans (congrArg (fun K : Set M ↦ K ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) hAll)
  have hMarks : F.endpoints ⊆ materialIntervalEndpointSet Γ := by
    rintro x ⟨⟨d,b⟩,rfl⟩
    cases b
    · exact Or.inl ⟨Sum.inr d,rfl⟩
    · exact Or.inr ⟨Sum.inr d,rfl⟩
  refine ⟨m,q,data,hCarrier',?_⟩
  intro g
  exact D.exists_indexed_materialBoundaryOccurrence F j hCharts hMin g graph owner hOwner hScoreCover data hr
    hC2 ((original_normalized_paths_eq_carriers graph).trans hAll) hCarrier' hMarks

include j hCharts hMin graph owner hOwner hScoreCover in
/-- The common physical refinement and oriented boundary of one selected
final face of a graph with component-indexed periodic carriers. -/
public theorem exists_indexed_commonMaterialBoundaryOccurrence (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target) :
    ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i + 1) → ℝ),
      MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
      (⋃ e : Σ i, Fin (m i), periodicGraphClosedEdge Γ q e) =
        (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
      ∃ (count : ℕ) (index : Fin count ≃ MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q f)
        (start : Fin count → Bool) (next : Equiv.Perm (Fin count)) (H : SlitBoundaryOccurrence next ≃ₜ Boundary),
        ∀ (i : Fin count) (t : I), (H (slitBoundaryPoint next i t)).val.project.val =
          slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1, start i) t := by
  obtain ⟨m,q,data,hCarrier,hFaces⟩ := D.exists_indexed_commonMaterialBoundaryOccurrences
    F j hCharts hMin graph owner hOwner hScoreCover hr hC2
  exact ⟨m,q,data,hCarrier,hFaces f⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
