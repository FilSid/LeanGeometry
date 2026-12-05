module

public import LeanGeometry.Ilmanen1995.MixedPeriodicFaceWalks
public import LeanGeometry.Ilmanen1995.GraphFaceFrontier
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith

/-! # Exact open edges and vertices of the finite periodic material graph -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {ι X : Type*} {γ : ι → ℝ → X} {a b : ι → ℝ} {B : ι → Set X}
  {n : ι → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}

local notation "Edge" => (Σ i, Fin (n i))

/-- The actual material vertices, with no multiplicity from repeated
parameter copies of the same point. -/
@[expose] public def periodicGraphVertices (γ : ι → ℝ → X)
    (p : ∀ i, Fin (n i + 1) → ℝ) : Set X := range (periodicEdgeEndpoint γ p)

/-- A closed graph edge retains its original curve and its original
parameter order, normalized affinely from the unit interval. -/
@[expose] public def periodicGraphEdgePath (γ : ι → ℝ → X)
    (p : ∀ i, Fin (n i + 1) → ℝ) (d : Edge) : ℝ → X :=
  γ d.1 ∘ lineMap (p d.1 d.2.castSucc) (p d.1 d.2.succ)

section Subdivision

variable [TopologicalSpace X] (graph : MaterialPeriodicSubdivision γ a b B n p)

include graph

private theorem edge_lt (d : Edge) : p d.1 d.2.castSucc < p d.1 d.2.succ :=
  graph.increasing d.1 Fin.castSucc_lt_succ

omit [TopologicalSpace X] graph in
private theorem endpoints_subset_vertices (d : Edge) :
    periodicGraphEdgeEndpoints γ p d ⊆ periodicGraphVertices γ p := by
  intro x hx
  rcases mem_insert_iff.mp hx with h | h
  · exact ⟨(d,false),h.symm⟩
  · exact ⟨(d,true),(mem_singleton_iff.mp h).symm⟩

omit [TopologicalSpace X] graph in
private theorem vertices_eq_union_endpoints :
    periodicGraphVertices γ p = ⋃ d : Edge, periodicGraphEdgeEndpoints γ p d := by
  ext x
  constructor
  · rintro ⟨⟨d,s⟩,rfl⟩
    refine mem_iUnion.mpr ⟨d,?_⟩
    cases s
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  · intro h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact endpoints_subset_vertices d hd

private theorem closedEdge_parts (d : Edge) : periodicGraphClosedEdge γ p d =
    periodicGraphOpenEdge γ p d ∪ periodicGraphEdgeEndpoints γ p d := by
  have h : Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ) =
      Ioo (p d.1 d.2.castSucc) (p d.1 d.2.succ) ∪ {p d.1 d.2.castSucc,p d.1 d.2.succ} := by
    ext t
    have hlt := edge_lt graph d
    simp only [mem_Icc,mem_union,mem_Ioo,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hl,hr⟩
      rcases lt_or_eq_of_le hl with hL | hL
      · rcases lt_or_eq_of_le hr with hR | hR
        · exact Or.inl ⟨hL,hR⟩
        · exact Or.inr (Or.inr hR)
      · exact Or.inr (Or.inl hL.symm)
    · rintro (⟨hl,hr⟩ | rfl | rfl)
      · exact ⟨hl.le,hr.le⟩
      · exact ⟨le_rfl,hlt.le⟩
      · exact ⟨hlt.le,le_rfl⟩
  simp only [periodicGraphClosedEdge,periodicGraphOpenEdge,periodicGraphEdgeEndpoints,
    h,image_union,image_pair]
  rfl

private theorem closedEdges_cover : (⋃ d : Edge, periodicGraphClosedEdge γ p d) = ⋃ i, B i := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨d.1,(graph.cover d.1).symm ▸ mem_iUnion.mpr ⟨d.2,hd⟩⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [graph.cover i] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩

private theorem openEdge_disjoint_vertices (d : Edge) :
    Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphVertices γ p) := by
  rw [vertices_eq_union_endpoints,disjoint_iUnion_right]
  exact graph.avoid_end d

private theorem openEdge_sdiff (d : Edge) :
    periodicGraphOpenEdge γ p d = periodicGraphClosedEdge γ p d \ periodicGraphVertices γ p := by
  rw [closedEdge_parts graph d]
  ext x
  refine ⟨fun hx ↦ ⟨Or.inl hx,fun hV ↦ disjoint_left.mp (openEdge_disjoint_vertices graph d) hx hV⟩,?_⟩
  rintro ⟨hx,hV⟩
  exact hx.elim id (fun h ↦ (hV (endpoints_subset_vertices d h)).elim)

private theorem openEdge_sdiff_subset (d : Edge) :
    periodicGraphOpenEdge γ p d ⊆ (⋃ i, B i) \ periodicGraphVertices γ p := by
  rw [openEdge_sdiff graph d,← closedEdges_cover graph]
  exact sdiff_subset_sdiff_left (subset_iUnion _ d)

private theorem openEdge_pairwise_disjoint :
    Pairwise (fun d e : Edge ↦ Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphOpenEdge γ p e)) := by
  intro d e hne
  refine disjoint_left.mpr ?_
  intro x hx hy
  have hxc : x ∈ periodicGraphClosedEdge γ p d ∩ periodicGraphClosedEdge γ p e :=
    ⟨image_mono Ioo_subset_Icc_self hx,image_mono Ioo_subset_Icc_self hy⟩
  rw [graph.meet d e hne] at hxc
  exact disjoint_left.mp (graph.avoid_end d d) hx hxc.1

private theorem graph_vertices_node (i : ι) {x : X} (hx : x ∈ range (γ i ∘ p i)) :
    x ∈ periodicGraphVertices γ p := by
  obtain ⟨k,rfl⟩ := hx
  have hi : 0 < n i := by have := graph.size i; omega
  refine Fin.cases ?_ (fun d ↦ ?_) k
  · let d : Fin (n i) := ⟨0,hi⟩
    exact ⟨(⟨i,d⟩,false),rfl⟩
  · exact ⟨(⟨i,d⟩,true),rfl⟩

/-- The actual graph splits into its distinct material vertices and
its disjoint open edges. All curve crossings are vertices, and removing
the material vertices leaves precisely the open-edge union. -/
public theorem MaterialPeriodicSubdivision.graph_vertex_edge_decomposition [Finite ι] :
    let V := periodicGraphVertices γ p
    let G := ⋃ i, B i
    V.Finite ∧ V ⊆ G ∧ V = ⋃ i, range (γ i ∘ p i) ∧
      IsCompact G ∧ (G \ V = ⋃ d : Edge, periodicGraphOpenEdge γ p d) ∧
      (∀ i j, i ≠ j → B i ∩ B j ⊆ V) ∧
      Pairwise (fun d e : Edge ↦ Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphOpenEdge γ p e)) := by
  intro V G
  have hV : V = ⋃ i, range (γ i ∘ p i) := by
    ext x
    constructor
    · rintro ⟨⟨d,s⟩,rfl⟩
      refine mem_iUnion.mpr ⟨d.1,?_⟩
      cases s
      · exact ⟨d.2.castSucc,rfl⟩
      · exact ⟨d.2.succ,rfl⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact graph_vertices_node graph i hi
  have hVC : V ⊆ G := by
    intro x hx
    change x ∈ periodicGraphVertices γ p at hx
    rw [vertices_eq_union_endpoints] at hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    change x ∈ ⋃ i, B i
    rw [← closedEdges_cover graph]
    refine mem_iUnion.mpr ⟨d,?_⟩
    rw [closedEdge_parts graph d]
    exact Or.inr hd
  have hGE : (G \ V) = ⋃ d : Edge, periodicGraphOpenEdge γ p d := by
    ext x
    constructor
    · intro hx
      have hPos : x ∈ ⋃ d : Edge, periodicGraphClosedEdge γ p d := (closedEdges_cover graph).symm ▸ hx.1
      obtain ⟨d,hd⟩ := mem_iUnion.mp hPos
      exact mem_iUnion.mpr ⟨d,(openEdge_sdiff graph d).symm ▸ ⟨hd,hx.2⟩⟩
    · intro hx
      obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      exact openEdge_sdiff_subset graph d hd
  refine ⟨finite_range _,hVC,hV,?_,hGE,?_,openEdge_pairwise_disjoint graph⟩
  · change IsCompact (⋃ i, B i)
    rw [← closedEdges_cover graph]
    exact isCompact_iUnion fun d ↦ isCompact_Icc.image (graph.continuous d.1)
  · intro i j hne x hx
    by_contra hnot
    have hh : x ∈ G \ V := ⟨mem_iUnion.mpr ⟨i,hx.1⟩,hnot⟩
    rw [hGE] at hh
    obtain ⟨d,hd⟩ := mem_iUnion.mp hh
    by_cases hi : i = d.1
    · exact disjoint_left.mp (materialPeriodicSubdivision_openEdge_owner graph d j
        (fun hj ↦ hne (hi.trans hj.symm))) hd hx.2
    · exact disjoint_left.mp (materialPeriodicSubdivision_openEdge_owner graph d i hi) hd hx.1

/-- An open material arc is connected, with the prescribed closed edge as
its closure. Its two endpoints are distinct material points. -/
public theorem MaterialPeriodicSubdivision.openEdge_geometry [T2Space X] (d : Edge) :
    IsConnected (periodicGraphOpenEdge γ p d) ∧
      closure (periodicGraphOpenEdge γ p d) = periodicGraphClosedEdge γ p d ∧
      periodicEdgeEndpoint γ p (d,false) ≠ periodicEdgeEndpoint γ p (d,true) := by
  have hlt := edge_lt graph d
  refine ⟨(isConnected_Ioo hlt).image _ (graph.continuous d.1).continuousOn,
    closure_open_edge_image_eq_closed_edge (graph.continuous d.1) hlt,?_⟩
  intro he
  have h := (graph.embed d).injective
    (show (fun t : Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ) ↦ γ d.1 t.val)
        ⟨p d.1 d.2.castSucc, left_mem_Icc.mpr hlt.le⟩ =
      (fun t : Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ) ↦ γ d.1 t.val)
        ⟨p d.1 d.2.succ, right_mem_Icc.mpr hlt.le⟩ from he)
  exact hlt.ne (congrArg Subtype.val h)

/-- The open material edge is precisely a connected component of the
graph with its physical vertex set removed. The finite closed edge
carriers make these components relatively open as well as closed. -/
public theorem MaterialPeriodicSubdivision.openEdge_eq_component [Finite ι] [T2Space X]
    (d : Edge) {x : X} (hx : x ∈ periodicGraphOpenEdge γ p d) :
    connectedComponentIn ((⋃ i, B i) \ periodicGraphVertices γ p) x =
      periodicGraphOpenEdge γ p d := by
  let D := (⋃ i, B i) \ periodicGraphVertices γ p
  let A : Set D := (Subtype.val : D → X) ⁻¹' periodicGraphOpenEdge γ p d
  have hClosed (e : Edge) : IsClosed (periodicGraphClosedEdge γ p e) :=
    (isCompact_Icc.image (graph.continuous e.1)).isClosed
  have hReading (e : Edge) :
      (Subtype.val : D → X) ⁻¹' periodicGraphOpenEdge γ p e =
      (Subtype.val : D → X) ⁻¹' periodicGraphClosedEdge γ p e := by
    ext z
    simp only [mem_preimage,openEdge_sdiff graph e,mem_sdiff]
    exact ⟨And.left,fun hz ↦ ⟨hz,z.property.2⟩⟩
  have hGE := (graph.graph_vertex_edge_decomposition).2.2.2.2.1
  have hAcomp : Aᶜ = ⋃ e : {e : Edge // e ≠ d},
        (Subtype.val : D → X) ⁻¹' periodicGraphClosedEdge γ p e.val := by
    ext z
    simp only [mem_compl_iff,mem_iUnion]
    constructor
    · intro hz
      have hZ : z.val ∈ (⋃ i, B i) \ periodicGraphVertices γ p := z.property
      rw [hGE] at hZ
      obtain ⟨e,he⟩ := mem_iUnion.mp hZ
      have hne : e ≠ d := fun h ↦ hz (show z.val ∈ periodicGraphOpenEdge γ p d from h ▸ he)
      exact ⟨⟨e,hne⟩,hReading e ▸ (show z ∈ (Subtype.val : D → X) ⁻¹' periodicGraphOpenEdge γ p e from he)⟩
    · rintro ⟨e,he⟩ hz
      have h := (hReading e.val).symm ▸ he
      exact disjoint_left.mp (openEdge_pairwise_disjoint graph e.property) h hz
  have hA : IsClopen A := by
    refine ⟨?_,?_⟩
    · change IsClosed ((Subtype.val : D → X) ⁻¹' periodicGraphOpenEdge γ p d)
      rw [hReading d]
      exact (hClosed d).preimage continuous_subtype_val
    · apply isClosed_compl_iff.mp
      rw [hAcomp]
      exact isClosed_iUnion_of_finite fun e ↦ (hClosed e.val).preimage continuous_subtype_val
  have hxD : x ∈ D := openEdge_sdiff_subset graph d hx
  refine subset_antisymm ?_
    ((graph.openEdge_geometry d).1.isPreconnected.subset_connectedComponentIn hx
      (openEdge_sdiff_subset graph d))
  rw [connectedComponentIn_eq_image hxD]
  exact image_subset_iff.mpr (hA.connectedComponent_subset (show (⟨x,hxD⟩ : D) ∈ A from hx))

/-- The actual open edges give a finite indexing of the connected
components of the vertex-deleted graph. Each index uses the interior
midpoint of its own interval as a representative. -/
public theorem MaterialPeriodicSubdivision.exists_openEdge_component_equiv [Finite ι] [T2Space X] :
    let D := (⋃ i, B i) \ periodicGraphVertices γ p
    ∃ E : Edge ≃ ConnectedComponents D,
      ∀ (d : Edge) (x : D), x.val ∈ periodicGraphOpenEdge γ p d → E d = ConnectedComponents.mk x := by
  classical
  intro D
  have hGE := (graph.graph_vertex_edge_decomposition).2.2.2.2.1
  let mid (d : Edge) := (p d.1 d.2.castSucc + p d.1 d.2.succ)/2
  have hMid (d : Edge) : γ d.1 (mid d) ∈ periodicGraphOpenEdge γ p d := by
    have h := edge_lt graph d
    exact mem_image_of_mem _ ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩
  let repr (d : Edge) : D := ⟨γ d.1 (mid d),openEdge_sdiff_subset graph d (hMid d)⟩
  let f (d : Edge) := ConnectedComponents.mk (repr d)
  have hf (d : Edge) (x : D) (hx : x.val ∈ periodicGraphOpenEdge γ p d) : f d = ConnectedComponents.mk x := by
    apply Eq.symm
    refine ConnectedComponents.coe_eq_coe'.mpr ?_
    have hComp := (graph.openEdge_eq_component d (hMid d)).symm ▸ hx
    rw [connectedComponentIn_eq_image (repr d).property] at hComp
    obtain ⟨z,hz,he⟩ := hComp
    exact Subtype.ext he ▸ hz
  have hfI : Injective f := by
    intro d e hde
    by_contra hne
    have h := ConnectedComponents.coe_eq_coe'.mp hde.symm
    have hComp : (repr e).val ∈ connectedComponentIn D (repr d).val := by
      rw [connectedComponentIn_eq_image (repr d).property]
      exact mem_image_of_mem _ h
    have hMem := graph.openEdge_eq_component d (hMid d) ▸ hComp
    exact disjoint_left.mp (openEdge_pairwise_disjoint graph hne) hMem (hMid e)
  have hfS : Surjective f := by
    intro C
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe C
    have hZ : z.val ∈ (⋃ i, B i) \ periodicGraphVertices γ p := z.property
    rw [hGE] at hZ
    obtain ⟨d,hd⟩ := mem_iUnion.mp hZ
    exact ⟨d,hf d z hd⟩
  exact ⟨Equiv.ofBijective f ⟨hfI,hfS⟩,hf⟩

omit [TopologicalSpace X] graph in
private theorem lineMap_embedding {l r : ℝ} (h : l < r) :
    IsEmbedding (lineMap l r : ℝ → ℝ) := by
  let E := (Homeomorph.mulLeft₀ (r-l) (sub_ne_zero.mpr h.ne')).trans (Homeomorph.addLeft l)
  have hE : (E : ℝ → ℝ) = lineMap l r := by
    funext t
    change l+(r-l)*t = lineMap l r t
    rw [lineMap_apply_module]
    ring
  rw [← hE]
  exact E.isEmbedding

/-- The normalized closed and open material arcs are genuine
homeomorphisms with affine unit parameters in the original orientation. -/
public theorem MaterialPeriodicSubdivision.exists_edge_unitInterval_homeomorphs (d : Edge) :
    ∃ E : I ≃ₜ periodicGraphClosedEdge γ p d,
      ∃ O : I° ≃ₜ periodicGraphOpenEdge γ p d,
        (∀ t : I, (E t).val = periodicGraphEdgePath γ p d t.val) ∧
        ∀ t : I°, (O t).val = periodicGraphEdgePath γ p d t.val := by
  let l := p d.1 d.2.castSucc
  let r := p d.1 d.2.succ
  let Q : ℝ → ℝ := lineMap l r
  let f (t : Icc l r) := γ d.1 t.val
  let g (t : Ioo l r) := γ d.1 t.val
  have hlt : l < r := edge_lt graph d
  have hQ : IsEmbedding Q := lineMap_embedding hlt
  have hI : Q '' I = Icc l r :=
    (segment_eq_image_lineMap ℝ l r).symm.trans (segment_eq_Icc hlt.le)
  have hO : Q '' I° = Ioo l r :=
    (openSegment_eq_image_lineMap ℝ l r).symm.trans (openSegment_eq_Ioo hlt)
  have hf : IsEmbedding f := (graph.embed d).isEmbedding
  have hg : IsEmbedding g := hf.comp (IsEmbedding.inclusion Ioo_subset_Icc_self)
  have hfRange : range f = periodicGraphClosedEdge γ p d := by
    ext z
    exact ⟨fun ⟨t,he⟩ ↦ ⟨t.val,t.property,he⟩,
      fun ⟨t,ht,he⟩ ↦ ⟨⟨t,ht⟩,he⟩⟩
  have hgRange : range g = periodicGraphOpenEdge γ p d := by
    ext z
    exact ⟨fun ⟨t,he⟩ ↦ ⟨t.val,t.property,he⟩,
      fun ⟨t,ht,he⟩ ↦ ⟨⟨t,ht⟩,he⟩⟩
  let E := ((hQ.homeomorphImage I).trans (Homeomorph.setCongr hI)).trans
    (hf.toHomeomorph.trans (Homeomorph.setCongr hfRange))
  let O := ((hQ.homeomorphImage I°).trans (Homeomorph.setCongr hO)).trans
    (hg.toHomeomorph.trans (Homeomorph.setCongr hgRange))
  exact ⟨E,O,fun _ ↦ rfl,fun _ ↦ rfl⟩

/-- Affine normalization of a nondegenerate edge multiplies its
coordinate derivative by the positive parameter interval length. -/
public theorem MaterialPeriodicSubdivision.edgePath_derivative
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : Edge) (χ : X → Y) (t : ℝ)
    (hχ : DifferentiableAt ℝ (χ ∘ γ d.1)
      (lineMap (p d.1 d.2.castSucc) (p d.1 d.2.succ) t)) :
    let l := p d.1 d.2.castSucc
    let r := p d.1 d.2.succ
    0 < r-l ∧ deriv (χ ∘ periodicGraphEdgePath γ p d) t =
      (r-l) • deriv (χ ∘ γ d.1) (lineMap l r t) := by
  intro l r
  refine ⟨sub_pos.mpr (edge_lt graph d),?_⟩
  change deriv ((χ ∘ γ d.1) ∘ lineMap l r) t = _
  exact (hχ.hasDerivAt.scomp t hasDerivAt_lineMap).deriv

/-- In a neighborhood of a material vertex, every other point of
the graph lies in exactly one actual open edge ending at that vertex.
The neighborhood is found by removing the other vertices and all
nonincident closed edge carriers. -/
public theorem MaterialPeriodicSubdivision.eventually_unique_incident_openEdge
    [Finite ι] [T2Space X] {x : X} (hx : x ∈ periodicGraphVertices γ p) :
    ∀ᶠ z in nhds x,
      (z ∈ ⋃ i, B i) ∧ z ≠ x ↔
        ∃! d : Edge, x ∈ periodicGraphEdgeEndpoints γ p d ∧ z ∈ periodicGraphOpenEdge γ p d := by
  let V := periodicGraphVertices γ p
  let G := ⋃ i, B i
  let K := ⋃ d : {d : Edge // x ∉ periodicGraphEdgeEndpoints γ p d}, periodicGraphClosedEdge γ p d.val
  have hK : IsClosed K := isClosed_iUnion_of_finite fun d ↦
    (isCompact_Icc.image (graph.continuous d.val.1)).isClosed
  have hxK : x ∉ K := by
    intro hh
    obtain ⟨d,hd⟩ := mem_iUnion.mp hh
    rw [closedEdge_parts graph d.val] at hd
    exact hd.elim (fun h ↦ disjoint_left.mp (openEdge_disjoint_vertices graph d.val) h hx) d.property
  have hV : V.Finite := (graph.graph_vertex_edge_decomposition).1
  have hVo : IsOpen (V \ {x})ᶜ := (show (V \ {x}).Finite from hV.sdiff).isClosed.isOpen_compl
  have hxV : x ∈ (V \ {x})ᶜ := fun h ↦ h.2 (mem_singleton _)
  have hGE : G \ V = ⋃ d : Edge, periodicGraphOpenEdge γ p d :=
    (graph.graph_vertex_edge_decomposition).2.2.2.2.1
  filter_upwards [hK.isOpen_compl.mem_nhds hxK,hVo.mem_nhds hxV] with z hzK hzV
  constructor
  · rintro ⟨hzG,hzx⟩
    have hnot : z ∉ V := fun h ↦ hzV ⟨h,hzx⟩
    have hZ : z ∈ G \ V := ⟨hzG,hnot⟩
    rw [hGE] at hZ
    obtain ⟨d,hd⟩ := mem_iUnion.mp hZ
    have hEnd : x ∈ periodicGraphEdgeEndpoints γ p d := by
      by_contra h
      exact hzK (mem_iUnion.mpr ⟨⟨d,h⟩,image_mono Ioo_subset_Icc_self hd⟩)
    refine ⟨d,⟨hEnd,hd⟩,fun e he ↦ ?_⟩
    by_contra h
    exact disjoint_left.mp (openEdge_pairwise_disjoint graph h) he.2 hd
  · rintro ⟨d,hd,-⟩
    refine ⟨(openEdge_sdiff_subset graph d hd.2).1,?_⟩
    intro h
    exact disjoint_left.mp (openEdge_disjoint_vertices graph d) hd.2 (h.symm ▸ hx)

end Subdivision

/-- Produce the embedded finite material graph from the actual periods.
Every prescribed or crossing point is a material vertex, and the
components between those vertices have their original injective unit
arc parametrizations. -/
public theorem exists_embedded_periodic_edge_graph_from_periods
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (γ : ι → ℝ → X) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hγ : ∀ i, Continuous (γ i))
    (hInj : ∀ i, InjOn (γ i) (Ioc (a i) (b i)))
    (hClosed : ∀ i, γ i (b i) = γ i (a i))
    (B : ι → Set X) (hB : ∀ i, B i = γ i '' Ioc (a i) (b i))
    (hFinite : ∀ i j, i ≠ j → (B i ∩ B j).Finite) {P : Set X} (hP : P.Finite) :
    ∃ (n : ι → ℕ) (p : ∀ i, Fin (n i+1) → ℝ),
      let Ed := Σ i, Fin (n i)
      let V := periodicGraphVertices γ p
      let G := ⋃ i, B i
      let D : Set X := G \ V
      MaterialPeriodicSubdivision γ a b B n p ∧
      V.Finite ∧ P ∩ G ⊆ V ∧ (∀ i j, i ≠ j → B i ∩ B j ⊆ V) ∧
      (G \ V = ⋃ d : Ed, periodicGraphOpenEdge γ p d) ∧
      (∀ d : Ed, ∃ E : I ≃ₜ periodicGraphClosedEdge γ p d,
        ∃ O : I° ≃ₜ periodicGraphOpenEdge γ p d,
          (∀ t : I, (E t).val = periodicGraphEdgePath γ p d t.val) ∧
          ∀ t : I°, (O t).val = periodicGraphEdgePath γ p d t.val) ∧
      ∃ E : Ed ≃ ConnectedComponents D,
        ∀ (d : Ed) (x : D), x.val ∈ periodicGraphOpenEdge γ p d →
          E d = ConnectedComponents.mk x := by
  obtain ⟨n,p,graph,hMark⟩ := exists_materialPeriodicSubdivision γ a b hab hγ hInj hClosed B hB hFinite hP
  obtain ⟨hV,_hSub,hNodes,_hClosed,hOpen,hCross,_hDisj⟩ := graph.graph_vertex_edge_decomposition
  refine ⟨n,p,graph,hV,?_,hCross,hOpen,graph.exists_edge_unitInterval_homeomorphs,
    graph.exists_openEdge_component_equiv⟩
  rintro x ⟨hxP,hxG⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxG
  exact hNodes.symm ▸ mem_iUnion.mpr ⟨i,hMark i ⟨hxP,hi⟩⟩

end LeanGeometry.Ilmanen1995
