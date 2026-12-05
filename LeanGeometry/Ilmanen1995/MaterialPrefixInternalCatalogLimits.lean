module

public import LeanGeometry.Ilmanen1995.MaterialPrefixInternalPortLimits
public import LeanGeometry.Ilmanen1995.MaterialPrefixBoundaryOpenOccurrences
public import LeanGeometry.Ilmanen1995.RegularBallInternalVertexCatalog
public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout
import all LeanGeometry.Ilmanen1995.RegularBallInternalVertexCatalog

/-! # Actual retained catalogue limits at internal cut vertices -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
  {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U) (depth : ConnectedComponents ↥U → ℕ)
  (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i, Fin (n i)
local notation "K" => RefinedSlitIndex F (n := n) f
set_option quotPrecheck false in
local notation "emb" => fun d : K ↦ (⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Edge)
set_option quotPrecheck false in
local notation "End(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (emb a.1,a.2) = x}
set_option quotPrecheck false in
local notation "Ret(" x ")" => {a : End(x) × Bool // a.1.val.1.1.val < depth f}
local notation "A" => F.finalFace f
local notation "B" => F.prefixFace f (depth f)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "Keep" => F.RetainedBoundaryShore depth (fun s : Shore ↦ Sigma.fst s)
set_option quotPrecheck false in
local notation "KeepEnd(" x ")" =>
  {u : Keep × Bool // periodicEdgeEndpoint Γ p (u.1.val.1,u.2) = x}

include data in
omit [T2Space M] [Finite ι] [Finite (ConnectedComponents ↥U)] in
private theorem exists_retained_endpoint_of_mem_prefixClosedSlits {x : M}
    (hMark : x ∈ V) (hCut : x ∈ F.prefixClosedSlits f (depth f)) :
    ∃ d : End(x), d.val.1.1.val < depth f := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hCut
  let c : ι ⊕ F.Cut := Sum.inr ⟨f,k.val⟩
  obtain ⟨j,t,ht,he⟩ := mem_iUnion.mp
    (data.cover c ▸ (show x ∈ Γ c '' I from hk))
  by_cases h₀ : t = p c j.castSucc
  · exact ⟨⟨(⟨k.val,j⟩,false),by
      change Γ c (p c j.castSucc) = x
      rwa [← h₀]⟩,k.property⟩
  by_cases h₁ : t = p c j.succ
  · exact ⟨⟨(⟨k.val,j⟩,true),by
      change Γ c (p c j.succ) = x
      rwa [← h₁]⟩,k.property⟩
  exact (disjoint_left.mp (data.avoids_marks ⟨c,j⟩)
    ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩,he⟩ hMark).elim

omit [T2Space M] [Finite ι] [Finite (ConnectedComponents ↥U)] in
private theorem retained_slit_edge_iff (d : K) :
    emb d ∈ range (MaterialIntervalSubdivision.retainedEdge (F.prefixArcEmbedding depth) n) ↔
      d.1.val < depth f := by
  constructor
  · rintro ⟨⟨c,i⟩,he⟩
    have h := congrArg Sigma.fst he
    change (F.prefixArcEmbedding depth) c = Sum.inr ⟨f,d.1⟩ at h
    cases c with
    | inl c => exact (Sum.inl_ne_inr h).elim
    | inr c =>
      have hc : c.val = ⟨f,d.1⟩ := Sum.inr.inj h
      exact (congrArg (fun d : F.Cut ↦ d.2.val < depth d.1) hc).mp c.property
  · intro hd
    exact ⟨⟨Sum.inr ⟨⟨f,d.1⟩,hd⟩,d.2⟩,rfl⟩

variable (L : F.RefinedBoundaryOpenShore α p f → unitInterval →
  ↥(MaterialCutOpen.boundary (F.finalFace f)))

include data hU hOutside L in
omit [T2Space M] in
private theorem closed_native_port_open_readout
    (_hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (d : K) (a b : Bool) (t : I°) :
    (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩
      (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam a t))).val =
      F.refinedSlitOpenEdgeLift α data hU hOutside f d b
        (F.refinedSlitDirectedOpenPoint α data f d a t) := by
  have hParam : F.refinedSlitParameter α data f d (materialShoreOutgoingParam a t) =
      F.refinedSlitDirectedOpenPoint α data f d a t := by
    apply Subtype.ext
    cases a <;> unfold refinedSlitDirectedOpenPoint <;> rfl
  exact (_hNative d b (materialShoreOutgoingParam a t)).trans
    (congrArg (F.refinedSlitOpenEdgeLift α data hU hOutside f d b) hParam)

include data hU hOutside L in
set_option maxHeartbeats 750000 in
/-- The retained, fully indexed open shores at an actual internal vertex
converge after forgetting the later cuts. Every coarse vertex visit has
exactly two retained ports. The closed shores need only agree with the
native signed slit lifts at open parameters. -/
public theorem exists_retainedInternalCatalogPortLimitEquiv
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hLocal : ∀ w : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B w.val ι))
    {x : M} (hx : x ∈ connectedComponentIn U (F.representative f).val) (hMark : x ∈ V)
    (hCut : x ∈ F.prefixClosedSlits f (depth f)) :
    let T (u : Keep × Bool) (t : I°) :=
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal
        (L u.1.val (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam u.2 t))).val
    (∀ u : KeepEnd(x), ∃ z : MaterialCutOpen B, z.project.val = x ∧ Tendsto (T u.val) N₀ (𝓝 z)) ∧
      ∀ z : MaterialCutOpen B, z.project.val = x →
        Nonempty (Bool ≃ {u : KeepEnd(x) // Tendsto (T u.val) N₀ (𝓝 z)}) := by
  intro T
  obtain ⟨d₀,hd₀⟩ := F.exists_retained_endpoint_of_mem_prefixClosedSlits α data f depth hMark hCut
  obtain ⟨hLimit,hCount⟩ := F.exists_internalPrefixVertexPortLimitEquiv
    α data f (depth f) hU hOutside hLocal hx hMark d₀ hd₀
  let toKeep (u : Ret(x)) : KeepEnd(x) :=
    let d := u.val.1.val.1
    ⟨(⟨⟨emb d,⟨some u.val.2,⟨d.1,rfl⟩⟩⟩,
      (F.retained_slit_edge_iff f depth d).mpr u.property⟩,u.val.1.val.2),u.val.1.property⟩
  have hKeep : Bijective toKeep := by
    constructor
    · intro u v huv
      have hEdge := congrArg (fun w : KeepEnd(x) ↦ w.val.1.val.1) huv
      have hFlag := congrArg (fun w : KeepEnd(x) ↦ w.val.2) huv
      have hSide := congrArg (fun w : KeepEnd(x) ↦ w.val.1.val.2.val) huv
      have hd : u.val.1.val.1 = v.val.1.val.1 := lift_injective F f hEdge
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hd hFlag)) (Option.some.inj hSide))
    · rintro ⟨⟨⟨⟨⟨c,k⟩,⟨sign,hSign⟩⟩,hKeep⟩,a⟩,he⟩
      cases sign with
      | none =>
        obtain ⟨⟨i,hi⟩,_⟩ := hSign
        change c = Sum.inl i at hi
        subst c
        let j : Fin (n (Sum.inl i) + 1) := if a then k.succ else k.castSucc
        have hOrd := data.ordered (Sum.inl i)
        have hj : p (Sum.inl i) j ∈ I :=
          ⟨hOrd.2.2.1 ▸ hOrd.2.1.monotone (Fin.zero_le j),
            hOrd.2.2.2 ▸ hOrd.2.1.monotone (Fin.le_last j)⟩
        have hX : α i (p (Sum.inl i) j) = x := by
          cases a <;> simpa [periodicEdgeEndpoint,j] using he
        exact (disjoint_left.mp (hOutside i) ⟨_,hj,hX⟩
          (connectedComponentIn_subset _ _ hx)).elim
      | some b =>
        obtain ⟨l,hl⟩ := hSign
        change c = Sum.inr ⟨f,l⟩ at hl
        subst c
        let d : K := ⟨l,k⟩
        have hd : d.1.val < depth f := (F.retained_slit_edge_iff f depth d).mp hKeep
        exact ⟨⟨(⟨(d,a),he⟩,b),hd⟩,rfl⟩
  let G : Ret(x) ≃ KeepEnd(x) := Equiv.ofBijective toKeep hKeep
  have hRead (u : Ret(x)) :
      T (G u).val =
        MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal ∘
          F.refinedSlitVertexPortLift α data f hU hOutside u.val := by
    funext t
    let d := u.val.1.val.1
    let a := u.val.1.val.2
    let b := u.val.2
    have hIndex : ((G u).val.1.val,(G u).val.2) =
        ((⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ : Shore),a) := rfl
    let W (k : Shore × Bool) :=
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal
        (L k.1 (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam k.2 t))).val
    have hLeft := congrArg W hIndex
    have hRight := congrArg
      (MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal)
      (closed_native_port_open_readout F α data f hU hOutside L hNative d a b t)
    exact hLeft.trans hRight
  refine ⟨?_,?_⟩
  · intro u
    obtain ⟨v,rfl⟩ := G.surjective u
    obtain ⟨z,hz,h⟩ := hLimit v
    exact ⟨z,hz,by rw [hRead]; exact h⟩
  · intro z hz
    obtain ⟨h⟩ := hCount z hz
    have hIff (a : Ret(x)) :
        Tendsto (MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal ∘
          F.refinedSlitVertexPortLift α data f hU hOutside a.val) N₀ (𝓝 z) ↔
        Tendsto (T (G a).val) N₀ (𝓝 z) :=
      Iff.of_eq (congrArg (fun g : ↥I° → MaterialCutOpen B ↦ Tendsto g N₀ (𝓝 z)) (hRead a)).symm
    exact ⟨h.trans (Equiv.subtypeEquiv G hIff)⟩


local notation "edge" => fun s : Shore ↦ Sigma.fst s

variable (P : MaterialCutOpen.RetainedBoundaryPresentation
    (F.prefixFace f (depth f)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier depth))
  (hRead : ∀ s t, (L s t).val.project.val =
    periodicGraphEdgePath (Sum.elim α F.path) p s.1 t.val)

include data hU hOutside L P hRead in
set_option maxHeartbeats 850000 in
/-- The actual closed retained shores have exactly two endpoint ports
at each internal prefix vertex. The retained lift is the native
boundary presentation of the canonical forget-cuts map. -/
public theorem exists_retainedInternalCatalog_endpoint_equiv
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hLocal : ∀ w : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B w.val ι))
    (hCanonical : ∀ w, (P.map w).val =
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val)
    (hL : ∀ s, Continuous (L s)) (hB : IsOpen B) (hMarks : F.endpoints ⊆ V)
    (z : ↥(MaterialCutOpen.boundary B)) (hInternal : z.val.project.val ∈ U)
    (hVertex : z.val.project.val ∈ periodicGraphVertices Γ p) :
    let R := F.retainedBoundaryShoreLift f depth α data P edge L hRead
    Nonempty (Bool ≃ {u : Keep × Bool // materialShoreEndpointAt R u = z}) := by
  intro R
  let x := z.val.project.val
  have hCl : x ∈ closure (connectedComponentIn U (F.representative f).val) :=
    closure_mono (show B ⊆ connectedComponentIn U (F.representative f).val from sdiff_subset)
      z.val.project.property
  have hx : x ∈ connectedComponentIn U (F.representative f).val :=
    closure_connectedComponentIn_inter_subset ⟨hCl,hInternal⟩
  have hCut : x ∈ F.prefixClosedSlits f (depth f) := by
    by_contra h
    have hf : x ∈ frontier B := z.property
    rw [hB.frontier_eq] at hf
    exact hf.2 ⟨hx,h⟩
  obtain ⟨hMark,_⟩ := F.internal_vertex_marks_and_slits α data hOutside hMarks hInternal hVertex
  obtain ⟨_,hLimits⟩ := F.exists_retainedInternalCatalogPortLimitEquiv
    α data f depth hU hOutside L hNative hLocal hx hMark hCut
  obtain ⟨E⟩ := hLimits z.val rfl
  let T (u : Keep × Bool) (t : I°) :=
    MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal
      (L u.1.val (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam u.2 t))).val
  let H (u : Keep × Bool) := materialShoreEndpointAt R u
  have hP : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : I)) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_comap
  have hLim (u : Keep × Bool) : Tendsto (T u) N₀ (𝓝 (H u).val) := by
    have hC := continuous_subtype_val.comp
      (F.continuous_retainedBoundaryShoreLift f depth α data P edge L hRead hL u.1)
    have hReadT (t : I°) : T u t = (R u.1
        (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam u.2 t))).val :=
      (hCanonical (F.retainedBoundaryFineShore f depth α data edge L hRead u.1 _)).symm
    rw [show T u = fun t ↦ (R u.1
      (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam u.2 t))).val from funext hReadT]
    rcases u with ⟨s,b⟩
    cases b
    · exact (hC.tendsto (0 : I)).comp hP
    · simp only [openUnitParam_materialShoreOutgoingParam_true]
      have hS : Tendsto (fun t ↦ unitInterval.symm (MaterialCutOpen.openUnitParam t)) N₀ (𝓝 (1 : I)) := by
        have h := (unitInterval.symmHomeomorph.continuous.tendsto (0 : I)).comp hP
        change Tendsto (fun t ↦ unitInterval.symm (MaterialCutOpen.openUnitParam t)) N₀
          (𝓝 (unitInterval.symm (0 : I))) at h
        rwa [unitInterval.symm_zero] at h
      exact (hC.tendsto (1 : I)).comp hS
  have hPhys (u : Keep × Bool) :
      (H u).val.project.val = periodicEdgeEndpoint Γ p (u.1.val.1,u.2) := by
    rcases u with ⟨s,b⟩
    change (R s (if b then 1 else 0)).val.project.val =
      periodicEdgeEndpoint Γ p (s.val.1,b)
    rw [F.retainedBoundaryShoreLift_project f depth α data P edge L hRead]
    cases b
    · exact (data.ends s.val.1).1
    · exact (data.ends s.val.1).2
  let _ : T2Space (MaterialCutOpen B) := MaterialCutOpen.t2Space
  let _ : NeBot N₀ := materialShoreOutgoingFilter_neBot
  let Q : {u : KeepEnd(x) // Tendsto (T u.val) N₀ (𝓝 z.val)} ≃ {u : Keep × Bool // H u = z} :=
    { toFun := fun a ↦ ⟨a.val.val,Subtype.ext (tendsto_nhds_unique (hLim a.val.val) a.property)⟩
      invFun := fun a ↦ ⟨⟨a.val,(hPhys a.val).symm.trans
        (congrArg (fun w : ↥(MaterialCutOpen.boundary B) ↦ w.val.project.val) a.property)⟩,
        by have h := hLim a.val; rw [a.property] at h; exact h⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨E.trans Q⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
