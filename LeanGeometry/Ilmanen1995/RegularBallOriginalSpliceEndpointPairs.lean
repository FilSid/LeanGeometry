module

public import LeanGeometry.Ilmanen1995.MaterialNativeShoreReadout
public import LeanGeometry.Ilmanen1995.MaterialPrefixSpliceShoreGerms
public import LeanGeometry.Ilmanen1995.RegularBallPrefixOriginalEndpointFibers
import all LeanGeometry.Ilmanen1995.RegularBallPrefixOriginalEndpointFibers

/-! # Literal normalized shore pairs at a new outer attachment -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "Plane" => ℝ × ℝ
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

private theorem closedShore_tendsto_outgoing_endpoint
    {M J : Type*} [TopologicalSpace M] {B : Set M}
    (L : J → I → ↥(MaterialCutOpen.boundary B)) (hL : ∀ s, Continuous (L s))
    (u : J × Bool) :
    Tendsto (fun t : I° ↦ (L u.1 (MaterialCutOpen.openUnitParam
      (materialShoreOutgoingParam u.2 t))).val) N₀ (𝓝 (materialShoreEndpointAt L u).val) := by
  have hP : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : I)) := by
    rw [nhds_induced,tendsto_comap_iff]
    exact tendsto_comap
  have hC : Continuous (fun t : I ↦ (L u.1 t).val) := continuous_subtype_val.comp (hL u.1)
  cases hb : u.2
  · simpa only [hb,materialShoreEndpointAt,Bool.false_eq_true,ite_false,
      materialShoreOutgoingParam_false,Function.comp_def] using (hC.tendsto (0 : I)).comp hP
  · have hS := (unitInterval.continuous_symm.tendsto (0 : I)).comp hP
    rw [unitInterval.symm_zero] at hS
    simpa only [hb,materialShoreEndpointAt,ite_true,openUnitParam_materialShoreOutgoingParam_true,
      Function.comp_def] using
      (hC.tendsto (1 : I)).comp hS

private theorem sigma_change_index {ι₀ : Type*} {A : ι₀ → Type*}
    (u : Σ i, A i) (i : ι₀) (h : u.1 = i) : u = ⟨i,h ▸ u.2⟩ := by
  cases u
  cases h
  rfl

namespace RegularBallCoordinateArrangement

variable {M E J : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite J]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph),
    F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph),
    PlanarCrosscutChainMinimizing (F.chart f '' connectedComponentIn
      (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
  (α : J → ℝ → M) {V : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i : J ⊕ F.Cut, Fin (n i)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "B" => F.finalFace f

include data in
omit [T2Space M] [FiniteDimensional ℝ E] [Finite J] in
private theorem cut_initial_or_terminal_child_readout
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (m : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool)
    (h : periodicEdgeEndpoint Γ p (⟨Sum.inr ⟨f,k⟩,m⟩,b) = (F.chart f).symm z) :
    (((z,w) = (F.cuts f)[k.val] ∧ b = false ∧ m.val = 0) ∨
      ((w,z) = (F.cuts f)[k.val] ∧ b = true ∧ m.val + 1 = n (Sum.inr ⟨f,k⟩))) := by
  let d : J ⊕ F.Cut := Sum.inr ⟨f,k⟩
  let node : Fin (n d + 1) := if b then m.succ else m.castSucc
  let g := Γ d
  have hg : InjOn g I := fun a ha t ht he ↦
    congrArg Subtype.val ((F.embedding f k).injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨t,ht⟩) he)
  have he : g (p d node) = (F.chart f).symm z := by
    cases b <;> exact h
  have hStrict := (data.ordered d).2.1
  have h0 := (data.ordered d).2.2.1
  have h1 := (data.ordered d).2.2.2
  rcases hDir with hL | hR
  · have hG : g 0 = (F.chart f).symm z := by
      change (F.chart f).symm (lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 0) = _
      rw [lineMap_apply_zero,← hL]
    have hn : p d node = 0 := hg (data.node_mem_unitInterval d node) unitInterval.zero_mem (he.trans hG.symm)
    have hNode : node = 0 := hStrict.injective (hn.trans h0.symm)
    left
    cases b
    · exact ⟨hL,rfl,congrArg Fin.val hNode⟩
    · exact (Nat.succ_ne_zero _ (congrArg Fin.val hNode)).elim
  · have hG : g 1 = (F.chart f).symm z := by
      change (F.chart f).symm (lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 1) = _
      rw [lineMap_apply_one,← hR]
    have hn : p d node = 1 := hg (data.node_mem_unitInterval d node) unitInterval.one_mem (he.trans hG.symm)
    have hNode : node = Fin.last (n d) := hStrict.injective (hn.trans h1.symm)
    right
    cases b
    · exact (Nat.ne_of_lt m.isLt (congrArg Fin.val hNode)).elim
    · exact ⟨hR,rfl,congrArg Fin.val hNode⟩

local notation "depthA" => fun (dep : ConnectedComponents ↥U → ℕ) ↦ F.prefixFace f (dep f)
local notation "retainedG" => fun (dep : ConnectedComponents ↥U → ℕ) ↦
  (⋃ i, α i '' I) ∪ F.prefixSlitCarrier dep
set_option quotPrecheck false in
local notation "retained" => fun dep ↦ F.RetainedBoundaryShore dep (fun s : Shore ↦ s.1)
set_option quotPrecheck false in
local notation "eraseRet" => fun dep (u : (retained dep) × Bool) ↦ (u.1.val,u.2)
set_option quotPrecheck false in
local notation "Bdry" X => ↥(MaterialCutOpen.boundary X)

include j hCharts hMin data in
set_option maxHeartbeats 1500000 in
/-- The actual closed normalized shores at a new cut's outer attachment
give two mixed pairs after insertion. The original ends coincide in
the preceding prefix. Each pair after insertion consists of the same
old normalized port and one of the two signed sides of the unique new
parent-child endpoint. -/
public theorem exists_original_splice_normalized_endpoint_pairs
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (hOld : (⋃ i, α i '' I) = D.graph)
    (hCover : (⋃ d : Edge, periodicGraphClosedEdge Γ p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog B
      (fun t : I° ↦ periodicGraphEdgePath Γ p e t.val) (F.RefinedOpenShoreLabel α p f e))
    (L : Shore → I → Bdry B) (hL : ∀ s, Continuous (L s))
    (hLRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val)
    (hNative : ∀ s (t : I°), (L s (MaterialCutOpen.openUnitParam t)).val = (C s.1).lift s.2 t)
    (depth₀ depth₁ : ConnectedComponents ↥U → ℕ)
    (P₀ : MaterialCutOpen.RetainedBoundaryPresentation (depthA depth₀) B (retainedG depth₀))
    (P₁ : MaterialCutOpen.RetainedBoundaryPresentation (depthA depth₁) B (retainedG depth₁))
    (k : Fin (F.cuts f).length) (h₀ : depth₀ f = k.val) (h₁ : depth₁ f = k.val+1)
    {z w : ℂ} (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) (hMark : (F.chart f).symm z ∈ V) :
    let x := (F.chart f).symm z
    let R₀ := F.retainedBoundaryShoreLift f depth₀ α data P₀ (fun s : Shore ↦ s.1) L hLRead
    let R₁ := F.retainedBoundaryShoreLift f depth₁ α data P₁ (fun s : Shore ↦ s.1) L hLRead
    let End₁ := {u : retained depth₁ × Bool // (materialShoreEndpointAt R₁ u).val.project.val = x}
    ∃ (pre : Bool → retained depth₀ × Bool) (post : Bool × Bool ≃ End₁)
      (sign : Equiv.Perm Bool) (m : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool),
      Injective pre ∧
      (∀ s, eraseRet depth₀ (pre s) = eraseRet depth₁ (post (s,false)).val) ∧
      (∀ s, (pre s).1.val.2.val = none) ∧
      (∀ s, (post (s,true)).val.1.val.2.val = some (sign s)) ∧
      (∀ s, ((post (s,true)).val.1.val.1,(post (s,true)).val.2) = (⟨Sum.inr ⟨f,k⟩,m⟩,b)) ∧
      (((z,w) = (F.cuts f)[k.val] ∧ b = false ∧ m.val = 0) ∨
        ((w,z) = (F.cuts f)[k.val] ∧ b = true ∧ m.val+1 = n (Sum.inr ⟨f,k⟩))) ∧
      materialShoreEndpointAt R₀ (pre false) = materialShoreEndpointAt R₀ (pre true) ∧
      (∀ u, materialShoreEndpointAt R₀ u = materialShoreEndpointAt R₀ (pre false) ↔
        ∃ s, u = pre s) ∧
      ∀ s t a b, materialShoreEndpointAt R₁ (post (s,a)).val =
        materialShoreEndpointAt R₁ (post (t,b)).val ↔ s = t := by
  classical
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  intro x R₀ R₁ End₁
  let ep (u : Shore × Bool) := periodicEdgeEndpoint Γ p (u.1.1,u.2)
  let End := {u : Shore × Bool // ep u = x}
  obtain ⟨Bc,hxC,E,sign,hOldSign,hNewSign,hPhysical,hLimits⟩ :=
    D.exists_marked_vertex_catalog_limitEquiv hr hC2 F j hCharts hMin f k hDir hGraph
      data hOld hCover hMark C
  let c (s : Bool) : MaterialCutOpen B := ⟨⟨x,hxC⟩,MaterialBankGerm.ofBank Bc s⟩
  have hFine (s a : Bool) : (materialShoreEndpointAt L (E (s,a)).val).val = c s := by
    let u := (E (s,a)).val
    have hd := closedShore_tendsto_outgoing_endpoint L hL u
    have he := hLimits s a
    have hEq : (fun t : I° ↦ (L u.1 (MaterialCutOpen.openUnitParam
        (materialShoreOutgoingParam u.2 t))).val) =
        fun t : I° ↦ (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t) :=
      funext fun t ↦ hNative u.1 _
    rw [hEq] at hd
    let : T2Space (MaterialCutOpen B) := MaterialCutOpen.t2Space
    let : NeBot N₀ := materialShoreOutgoingFilter_neBot
    exact tendsto_nhds_unique hd he
  have hc : Injective c := by
    intro s t he
    exact (MaterialBankGerm.equivBank Bc).injective (eq_of_heq (MaterialCutOpen.mk.inj he).2)
  have hOwn (u : Shore × Bool) (hu : ep u = x) {i : Fin (F.cuts f).length}
      (hi : u.1.1.1 = Sum.inr ⟨f,i⟩) : i = k := by
    by_contra hn
    have h := D.fullEndpoint_mem_underlying_path F α data (u.1.1,u.2)
    change ep u ∈ Γ u.1.1.1 '' I at h
    rw [hu,hi] at h
    exact D.material_original_endpoint_not_mem_other_closed_slit F f (j f) (hCharts f)
      (hMin f) k hDir hGraph i hn h
  obtain ⟨m,b,hm⟩ : ∃ (m : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool),
      ((E (false,true)).val.1.1,(E (false,true)).val.2) = (⟨Sum.inr ⟨f,k⟩,m⟩,b) := by
    let u := (E (false,true)).val
    have ha := u.1.2.property
    rw [show u.1.2.val = some (sign false) from hNewSign false] at ha
    obtain ⟨i,hi⟩ := ha
    have hiK := hOwn u (E (false,true)).property hi
    subst i
    refine ⟨hi ▸ u.1.1.2,u.2,?_⟩
    exact congrArg (fun d : Edge ↦ (d,u.2)) (sigma_change_index u.1.1 _ hi)
  have hmRead (s : Bool) :
      ((E (s,true)).val.1.1,(E (s,true)).val.2) = (⟨Sum.inr ⟨f,k⟩,m⟩,b) := by
    cases s
    · exact hm
    · exact hPhysical.symm.trans hm
  have hmEp : periodicEdgeEndpoint Γ p (⟨Sum.inr ⟨f,k⟩,m⟩,b) = x := by
    rw [← hm]
    exact (E (false,true)).property
  have hFlag := D.cut_initial_or_terminal_child_readout F f α data k hDir m b hmEp
  have hKeptOld (s : Bool) (d : ConnectedComponents ↥U → ℕ) :
      (E (s,false)).val.1.1 ∈ Set.range
        (MaterialIntervalSubdivision.retainedEdge (F.prefixArcEmbedding (ι := J) d) n) := by
    have hl := (E (s,false)).val.1.2.property
    rw [hOldSign s] at hl
    obtain ⟨⟨i,hi⟩,_⟩ := hl
    exact (D.edge_retained_iff_index F d _).mpr ⟨Sum.inl i,hi.symm⟩
  have hKeptNew (s : Bool) :
      (E (s,true)).val.1.1 ∈ Set.range
        (MaterialIntervalSubdivision.retainedEdge (F.prefixArcEmbedding (ι := J) depth₁) n) := by
    have he : (E (s,true)).val.1.1 = ⟨Sum.inr ⟨f,k⟩,m⟩ := congrArg Prod.fst (hmRead s)
    rw [he]
    apply (D.edge_retained_iff_index F depth₁ _).mpr
    exact ⟨Sum.inr ⟨⟨f,k⟩,h₁.symm ▸ Nat.lt_succ_self k.val⟩,rfl⟩
  have hKeptAll (u : End) :
      u.val.1.1 ∈ Set.range
        (MaterialIntervalSubdivision.retainedEdge (F.prefixArcEmbedding (ι := J) depth₁) n) := by
    obtain ⟨⟨s,t⟩,rfl⟩ := E.surjective u
    cases t
    · exact hKeptOld s depth₁
    · exact hKeptNew s
  have hRetProj (dep : ConnectedComponents ↥U → ℕ)
      (P : MaterialCutOpen.RetainedBoundaryPresentation (depthA dep) B (retainedG dep))
      (u : retained dep × Bool) :
      (materialShoreEndpointAt
        (F.retainedBoundaryShoreLift f dep α data P (fun s : Shore ↦ s.1) L hLRead) u).val.project.val =
        ep (eraseRet dep u) := by
    have h := F.retainedBoundaryShoreLift_project f dep α data P (fun s : Shore ↦ s.1)
      L hLRead u.1 (if u.2 then 1 else 0)
    cases hb : u.2 <;> simpa [materialShoreEndpointAt,hb,ep,periodicEdgeEndpoint,
      periodicGraphEdgePath] using h
  have hPostProj (u : retained depth₁ × Bool) :
      (materialShoreEndpointAt R₁ u).val.project.val = ep (eraseRet depth₁ u) :=
    hRetProj depth₁ P₁ u
  let read : End ≃ End₁ :=
    { toFun := fun u ↦ ⟨(⟨u.val.1,hKeptAll u⟩,u.val.2),(hPostProj _).trans u.property⟩
      invFun := fun v ↦ ⟨eraseRet depth₁ v.val,(hPostProj _).symm.trans v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let post := E.trans read
  let pre (s : Bool) : retained depth₀ × Bool :=
    (⟨(E (s,false)).val.1,hKeptOld s depth₀⟩,(E (s,false)).val.2)
  have hpInj : Injective pre := fun s t he ↦ congrArg Prod.fst (E.injective
    (Subtype.ext (congrArg (eraseRet depth₀) he)))
  have hPreProj (s : Bool) : (materialShoreEndpointAt R₀ (pre s)).val.project.val = x :=
    (hRetProj depth₀ P₀ (pre s)).trans (E (s,false)).property
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSingle⟩ :=
    D.exists_original_frontier_prefixSplice_shore_banks hr hC2 F f (j f) (hCharts f) (hMin f) k hDir hGraph
  have hSingle' : ∃! u : Bdry (depthA depth₀), u.val.project.val = x := by
    rw [show depthA depth₀ = F.prefixFace f k.val from congrArg (F.prefixFace f) h₀]
    exact hSingle
  obtain ⟨v,hv,hu⟩ := hSingle'
  have hPre : materialShoreEndpointAt R₀ (pre false) = materialShoreEndpointAt R₀ (pre true) :=
    (hu _ (hPreProj false)).trans (hu _ (hPreProj true)).symm
  let excl := ⋃ d : {d : Fin (F.cuts f).length // d ≠ k}, F.path ⟨f,d.val⟩ '' I
  have hExcl : IsClosed excl := isClosed_iUnion_of_finite fun d ↦ F.isClosed_closed_path ⟨f,d.val⟩
  have hxExcl : x ∉ excl := by
    intro h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact D.material_original_endpoint_not_mem_other_closed_slit F f (j f) (hCharts f)
      (hMin f) k hDir hGraph d.val d.property hd
  have hLocal : depthA depth₁ =ᶠ[𝓝 x] B := by
    filter_upwards [hExcl.isOpen_compl.eventually_mem hxExcl] with a ha
    apply propext
    constructor
    · rintro ⟨haC,haD⟩
      refine ⟨haC,fun haAll ↦ ?_⟩
      obtain ⟨d,hd⟩ := mem_iUnion.mp haAll
      by_cases he : d = k
      · subst d
        exact haD (mem_iUnion.mpr ⟨⟨k,h₁.symm ▸ Nat.lt_succ_self k.val⟩,hd⟩)
      · exact ha (mem_iUnion.mpr ⟨⟨d,he⟩,hd⟩)
    · exact fun h ↦ F.finalFace_subset_prefixFace f (depth₁ f) h
  have hXcut : x ∈ F.path ⟨f,k⟩ '' I := by
    have h := D.fullEndpoint_mem_underlying_path F α data (⟨Sum.inr ⟨f,k⟩,m⟩,b)
    exact hmEp ▸ h
  have hK₀ : ¬ k.val < depth₀ f := by rw [h₀]; exact lt_irrefl _
  have hPreAll (u : retained depth₀ × Bool) :
      materialShoreEndpointAt R₀ u = materialShoreEndpointAt R₀ (pre false) ↔ ∃ s, u = pre s := by
    constructor
    · intro hu
      have huX : ep (eraseRet depth₀ u) = x := (hRetProj depth₀ P₀ u).symm.trans
        ((congrArg (fun z : Bdry (depthA depth₀) ↦ z.val.project.val) hu).trans (hPreProj false))
      have huSign : u.1.val.2.val = none :=
        (D.retained_port_iff_unsigned_at_inactive_original_attachment F j hCharts hMin f depth₀ α
          data hGraph k hK₀ hXcut (eraseRet depth₀ u) huX).mp u.1.property
      obtain ⟨⟨s,t⟩,he⟩ := E.surjective ⟨eraseRet depth₀ u,huX⟩
      have he' : (E (s,t)).val = eraseRet depth₀ u := congrArg Subtype.val he
      cases t
      · refine ⟨s,?_⟩
        exact Prod.ext (Subtype.ext (congrArg (fun a : Shore × Bool ↦ a.1) he'.symm))
          (congrArg (fun a : Shore × Bool ↦ a.2) he'.symm)
      · have hc := (hNewSign s).symm.trans ((congrArg (fun w : Shore × Bool ↦ w.1.2.val) he').trans huSign)
        exact (Option.some_ne_none _ hc).elim
    · rintro ⟨s,rfl⟩
      cases s
      · rfl
      · exact hPre.symm
  refine ⟨pre,post,sign,m,b,hpInj,fun _ ↦ rfl,hOldSign,hNewSign,hmRead,hFlag,hPre,hPreAll,?_⟩
  intro s t a b'
  let fine (u : retained depth₁ × Bool) :=
    F.retainedBoundaryFineShore f depth₁ α data (fun s : Shore ↦ s.1) L hLRead u.1
      (if u.2 then 1 else 0)
  have hMap (u : retained depth₁ × Bool) : materialShoreEndpointAt R₁ u = P₁.map (fine u) := rfl
  have hLift (s a : Bool) : (fine (post (s,a)).val).val.val = c s := hFine s a
  have hFx : (fine (post (s,a)).val).val.val.project.val = x :=
    congrArg (fun w : MaterialCutOpen B ↦ w.project.val) (hLift s a)
  rw [hMap,hMap,P₁.eq_iff_of_eventuallyEq _ _ (hFx.symm ▸ hLocal)]
  constructor
  · intro h
    exact hc ((hLift s a).symm.trans
      ((congrArg (fun w ↦ w.val.val) h).trans (hLift t b')))
  · intro h
    exact Subtype.ext (Subtype.ext ((hLift s a).trans (h ▸ (hLift t b').symm)))

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
