module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalogSections
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
public import LeanGeometry.Ilmanen1995.MaterialSlitVertexEndpointTable
import all LeanGeometry.Ilmanen1995.MaterialSlitLocalRays
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
import all LeanGeometry.Ilmanen1995.MaterialSlitVertexEndpointTableLimits

/-! # Internal two-port limit fibers in the actual mixed boundary catalog -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
  {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "E" => (Σ i, Fin (n i))
local notation "K" => (RefinedSlitIndex F (n := n) f)
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "Γ" => Sum.elim α F.path
local notation "A" => F.finalFace f
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "LocalEnd(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}
local notation "CatalogEnd(" x ")" => {u : Shore × Bool // periodicEdgeEndpoint Γ p (Sigma.fst (Prod.fst u),Prod.snd u) = x}
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

omit [T2Space M] [Finite ι] [Finite (ConnectedComponents ↥U)] in
include data in
private theorem internal_vertex_marks_and_slits
    (hOutside : ∀ e, Disjoint (α e '' I) U) (hMarks : F.endpoints ⊆ V)
    {x : M} (hx : x ∈ U) (hVertex : x ∈ periodicGraphVertices Γ p) :
    x ∈ V ∧ x ∈ ⋃ d : F.Cut, F.path d '' I := by
  obtain ⟨⟨⟨i,k⟩,s⟩,he⟩ := hVertex
  let j : Fin (n i+1) := if s then k.succ else k.castSucc
  have hRead : Γ i (p i j) = x := by cases s <;> exact he
  have hOrd := data.ordered i
  have hIn : p i j ∈ I := ⟨hOrd.2.2.1 ▸ hOrd.2.1.monotone (Fin.zero_le j),
    hOrd.2.2.2 ▸ hOrd.2.1.monotone (Fin.le_last j)⟩
  have hImage : x ∈ Γ i '' I := ⟨p i j,hIn,hRead⟩
  cases i with
  | inl i => exact (disjoint_left.mp (hOutside i) hImage hx).elim
  | inr d =>
    refine ⟨?_,mem_iUnion.mpr ⟨d,hImage⟩⟩
    have hNode : x ∈ range (Γ (Sum.inr d) ∘ p (Sum.inr d)) := ⟨j,hRead⟩
    rw [data.nodes (Sum.inr d)] at hNode
    rcases mem_insert_iff.mp hNode with h0 | h
    · exact hMarks ⟨(d,false),h0.symm⟩
    · rcases mem_insert_iff.mp h with h1 | hV
      · exact hMarks ⟨(d,true),h1.symm⟩
      · exact hV.1

private def internalPortToCatalog {x : M} (e : LocalEnd(x) × Bool) : CatalogEnd(x) :=
  ⟨(⟨lift e.1.val.1,⟨some e.2,⟨e.1.val.1.1,rfl⟩⟩⟩,e.1.val.2),e.1.property⟩

omit [T2Space M] [Finite ι] [Finite (ConnectedComponents ↥U)] in
include data in
private theorem internalPortToCatalog_bijective {x : M}
    (hOther : ∀ d : E, x ∈ periodicGraphClosedEdge Γ p d → d ∈ range lift) :
    Bijective (F.internalPortToCatalog α (p := p) f (x := x)) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have hD : a.1.val.1 = b.1.val.1 := lift_injective F f
      (congrArg (fun e : CatalogEnd(x) ↦ e.val.1.1) h)
    have hEnd : a.1.val.2 = b.1.val.2 :=
      congrArg (fun e : CatalogEnd(x) ↦ e.val.2) h
    have hSign : a.2 = b.2 := Option.some.inj
      (congrArg (fun e : CatalogEnd(x) ↦ e.val.1.2.val) h)
    exact Prod.ext (Subtype.ext (Prod.ext hD hEnd)) hSign
  · rintro ⟨⟨⟨e,s⟩,k⟩,he⟩
    have hlt : p e.1 e.2.castSucc ≤ p e.1 e.2.succ :=
      (data.ordered e.1).2.1.monotone (Fin.castSucc_le_succ e.2)
    have hx : x ∈ periodicGraphClosedEdge Γ p e := by
      rw [← he]
      cases k
      · exact mem_image_of_mem _ (left_mem_Icc.mpr hlt)
      · exact mem_image_of_mem _ (right_mem_Icc.mpr hlt)
    obtain ⟨c,rfl⟩ := hOther e hx
    rcases s with ⟨s,hs⟩
    cases s with
    | none =>
      obtain ⟨⟨i,hEq⟩,_⟩ := hs
      exact (Sum.inr_ne_inl (show (Sum.inr ⟨f,c.1⟩ : ι ⊕ F.Cut) = Sum.inl i from hEq)).elim
    | some b => exact ⟨(⟨(c,k),he⟩,b),rfl⟩

variable (hU : IsOpen U) (hOutside : ∀ e, Disjoint (α e '' I) U)
  (C : (e : Σ i : ι ⊕ F.Cut, Fin (n i)) → MaterialOpenEdgeLiftCatalog (F.finalFace f)
    (fun t : Ioo (0 : ℝ) 1 ↦ periodicGraphEdgePath (Sum.elim α F.path) p e t.val)
    (F.RefinedOpenShoreLabel α p f e))

omit [T2Space M] in
private theorem internalPortToCatalog_lift (hRead : ∀ (j : Fin (F.cuts f).length) (k : Fin (n (Sum.inr ⟨f,j⟩))) (b : Bool) (t : I°),
      (C ⟨Sum.inr ⟨f,j⟩,k⟩).lift ⟨some b,⟨j,rfl⟩⟩ t =
        F.refinedSlitOpenEdgeLift α data hU hOutside f ⟨j,k⟩ b
          (F.refinedSlitParameter α data f ⟨j,k⟩ t)) {x : M}
    (u : LocalEnd(x) × Bool) (t : I°) :
    let c := (F.internalPortToCatalog α (p := p) f u).val
    (C c.1.1).lift c.1.2 (materialShoreOutgoingParam c.2 t) =
      F.refinedSlitVertexPortLift α data f hU hOutside u t := by
  rcases u with ⟨⟨⟨⟨j,k⟩,s⟩,he⟩,b⟩
  change (C ⟨Sum.inr ⟨f,j⟩,k⟩).lift ⟨some b,⟨j,rfl⟩⟩
    (materialShoreOutgoingParam s t) =
    F.refinedSlitOpenEdgeLift α data hU hOutside f ⟨j,k⟩ b
      (F.refinedSlitDirectedOpenPoint α data f ⟨j,k⟩ s t)
  rw [hRead j k]
  congr 1
  apply Subtype.ext
  cases s <;> unfold refinedSlitDirectedOpenPoint <;> rfl

/-- At an internal vertex in the very same refined boundary catalog, the
ports tending to the specified actual boundary visit consist of exactly
two labels. Their outgoing parameter is the catalog's reflected or
unreflected parameter according to the actual endpoint copy. -/
public theorem exists_internalVertexCatalogLimitEquiv (hRead : ∀ (j : Fin (F.cuts f).length) (k : Fin (n (Sum.inr ⟨f,j⟩))) (b : Bool) (t : I°),
      (C ⟨Sum.inr ⟨f,j⟩,k⟩).lift ⟨some b,⟨j,rfl⟩⟩ t =
        F.refinedSlitOpenEdgeLift α data hU hOutside f ⟨j,k⟩ b
          (F.refinedSlitParameter α data f ⟨j,k⟩ t))
    (hMarks : F.endpoints ⊆ V) (z : ↥(MaterialCutOpen.boundary A))
    (hInternal : z.val.project.val ∈ U)
    (hVertex : z.val.project.val ∈ periodicGraphVertices Γ p) :
    Nonempty (Bool ≃ {u : Shore × Bool //
      periodicEdgeEndpoint Γ p (u.1.1,u.2) = z.val.project.val ∧
      Tendsto (fun t : I° ↦ (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t))
        N₀ (𝓝 z.val)}) := by
  let x := z.val.project.val
  have hx : x ∈ connectedComponentIn U (F.representative f).val :=
    closure_connectedComponentIn_inter_subset
      ⟨closure_mono (show A ⊆ connectedComponentIn U _ from sdiff_subset) z.val.project.property,
        hInternal⟩
  obtain ⟨hMark,hSlit⟩ := F.internal_vertex_marks_and_slits α data hOutside hMarks hInternal hVertex
  obtain ⟨m,B,order,after,ports,hPorts,hLimit,hFiber,hExact⟩ :=
    F.exists_internalSlit_vertexEndpointTable α data f hU hOutside x hx hMark hVertex hSlit
  obtain ⟨_,_,_,hOther,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_local_radial_decomposition α data f hOutside x hx hMark
  let T : (LocalEnd(x) × Bool) ≃ CatalogEnd(x) :=
    Equiv.ofBijective (F.internalPortToCatalog α (p := p) f) (F.internalPortToCatalog_bijective α data f hOther)
  obtain ⟨i,hi,_⟩ := hFiber z.val rfl
  let Q (u : LocalEnd(x) × Bool) :=
    Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside u) N₀ (𝓝 z.val)
  let R (u : CatalogEnd(x)) :=
    Tendsto (fun t : I° ↦ (C u.val.1.1).lift u.val.1.2 (materialShoreOutgoingParam u.val.2 t))
      N₀ (𝓝 z.val)
  have hQR (u : LocalEnd(x) × Bool) : Q u ↔ R (T u) := by
    have he : (fun t : I° ↦ (C (T u).val.1.1).lift (T u).val.1.2
      (materialShoreOutgoingParam (T u).val.2 t)) =
      F.refinedSlitVertexPortLift α data f hU hOutside u :=
      funext (F.internalPortToCatalog_lift α data f hU hOutside C hRead u)
    unfold Q R
    rw [he]
  let first (b : Bool) : {u // Q u} := ⟨ports (i,b),by
    change Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside (ports (i,b))) N₀ (𝓝 z.val)
    simpa only [hi] using hLimit i b⟩
  have hFirst : Bijective first := by
    refine ⟨fun a b h ↦ congrArg Prod.snd (ports.injective (congrArg Subtype.val h)),?_⟩
    rintro ⟨u,hu⟩
    have hu' : Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside u) N₀ (𝓝 (B.centerBankLift i)) :=
      hi.symm ▸ hu
    rcases (hExact i u).mp hu' with h | h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩
  exact ⟨((Equiv.ofBijective first hFirst).trans (Equiv.subtypeEquiv T hQR)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun u : Shore × Bool =>
      Tendsto (fun t : I° ↦ (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)) N₀ (𝓝 z.val)))⟩

/-- A catalog port whose endpoint is internal has an actual cut-open
boundary limit in its normalized outgoing parameter. Its physical
endpoint lies on the frontier by continuity of the underlying edge. -/
public theorem exists_internalVertexCatalogPortLimit
    (hRead : ∀ (j : Fin (F.cuts f).length) (k : Fin (n (Sum.inr ⟨f,j⟩))) (b : Bool) (t : I°),
      (C ⟨Sum.inr ⟨f,j⟩,k⟩).lift ⟨some b,⟨j,rfl⟩⟩ t =
        F.refinedSlitOpenEdgeLift α data hU hOutside f ⟨j,k⟩ b
          (F.refinedSlitParameter α data f ⟨j,k⟩ t))
    (hMarks : F.endpoints ⊆ V) (u : Shore × Bool)
    (hInternal : periodicEdgeEndpoint Γ p (u.1.1,u.2) ∈ U) :
    ∃ z : ↥(MaterialCutOpen.boundary A),
      Tendsto (fun t : I° ↦ (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t))
        N₀ (𝓝 z.val) := by
  let x := periodicEdgeEndpoint Γ p (u.1.1,u.2)
  let a (t : I°) := (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)
  let g := slitDirectedEdgePath (materialSlitEdgePath Γ p) (u.1.1,u.2)
  have hP : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : unitInterval)) := by
    rw [nhds_induced,tendsto_comap_iff]
    exact tendsto_comap
  have hg : Tendsto (g ∘ MaterialCutOpen.openUnitParam) N₀ (𝓝 x) := by
    have he : g 0 = x := data.directedPath_start _
    have hC : Continuous g := (data.directedPath_embedding _).continuous
    simpa only [he] using (hC.tendsto (0 : unitInterval)).comp hP
  let _ : NeBot N₀ := materialShoreOutgoingFilter_neBot
  have hMaterial (t : I°) : (a t).project.val = g (MaterialCutOpen.openUnitParam t) := by
    change ((C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)).project.val = _
    rw [(C u.1.1).project_lift]
    cases h : u.2 <;> simp [g,slitDirectedEdgePath,materialSlitEdgePath,MaterialCutOpen.openUnitParam,h]
  have hFront : x ∈ frontier A := by
    apply isClosed_frontier.mem_of_tendsto hg
    refine Eventually.of_forall fun t ↦ ?_
    change g (MaterialCutOpen.openUnitParam t) ∈ frontier A
    rw [← hMaterial t]
    exact (C u.1.1).boundary_lift u.1.2 (materialShoreOutgoingParam u.2 t)
  have hx : x ∈ connectedComponentIn U (F.representative f).val :=
    closure_connectedComponentIn_inter_subset
      ⟨closure_mono (show A ⊆ connectedComponentIn U _ from sdiff_subset) (frontier_subset_closure hFront),
        hInternal⟩
  have hVertex : x ∈ periodicGraphVertices Γ p := mem_range_self (u.1.1,u.2)
  obtain ⟨hMark,hSlit⟩ := F.internal_vertex_marks_and_slits α data hOutside hMarks hInternal hVertex
  obtain ⟨m,B,order,after,ports,hPorts,hLimit,hFiber,hExact⟩ :=
    F.exists_internalSlit_vertexEndpointTable α data f hU hOutside x hx hMark hVertex hSlit
  obtain ⟨_,_,_,hOther,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_local_radial_decomposition α data f hOutside x hx hMark
  obtain ⟨v,hv⟩ := (F.internalPortToCatalog_bijective α data f hOther).2
    (⟨u,rfl⟩ : CatalogEnd(x))
  obtain ⟨⟨i,b⟩,rfl⟩ := ports.surjective v
  have he : (F.internalPortToCatalog α (p := p) f (ports (i,b))).val = u := congrArg Subtype.val hv
  refine ⟨⟨B.centerBankLift i,hFront⟩,?_⟩
  let R (w : Shore × Bool) (t : I°) := (C w.1.1).lift w.1.2 (materialShoreOutgoingParam w.2 t)
  have hReadout (t : I°) :
      R (F.internalPortToCatalog α (p := p) f (ports (i,b))).val t =
        F.refinedSlitVertexPortLift α data f hU hOutside (ports (i,b)) t :=
    F.internalPortToCatalog_lift α data f hU hOutside C hRead (ports (i,b)) t
  exact (hLimit i b).congr' (Eventually.of_forall fun t ↦
    (hReadout t).symm.trans (congrArg (fun w ↦ R w t) he))

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
