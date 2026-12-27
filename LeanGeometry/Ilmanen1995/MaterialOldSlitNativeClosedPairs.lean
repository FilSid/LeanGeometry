module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitRefinedPortGeometry
public import LeanGeometry.Ilmanen1995.MaterialOldSlitLowerPortPersistence
public import LeanGeometry.Ilmanen1995.MaterialForgetCutsLocalReadout
public import LeanGeometry.Ilmanen1995.MaterialPrefixNewSlitMidpoints

/-! # Native signed retained shores in an old-slit contact chart -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Filter Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "inUnit" => MaterialCutOpen.openUnitParam

variable {M ι : Type*} [TopologicalSpace M] [Finite ι] {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U) (depth : ConnectedComponents ↥U → ℕ)
  (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' Icc (0 : ℝ) 1) U)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i, Fin (n i)
local notation "K" => MaterialFaceSlitFamily.RefinedSlitIndex F (n := n) f
set_option quotPrecheck false in
local notation "emb" => fun d : K ↦ (⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Edge)
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α p f
local notation "B" => MaterialFaceSlitFamily.prefixFace F f (depth f)
local notation "Fine" => MaterialFaceSlitFamily.finalFace F f
local notation "edge" => fun s : Shore ↦ Sigma.fst s

variable (L : F.RefinedBoundaryOpenShore α p f → Icc (0 : ℝ) 1 →
    ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier depth))
  (hRead : ∀ s t, (L s t).val.project.val =
    periodicGraphEdgePath (Sum.elim α F.path) p s.1 t.val)

local notation "R" => MaterialFaceSlitFamily.retainedBoundaryShoreLift F f depth α data P edge L hRead
local notation "keep" => MaterialFaceSlitFamily.retainedNativeSlitShore F α (p := p) f depth

include data hU hOutside in
/-- At every retained normalized open parameter the canonical prefix
shore has exactly the same signed open-point readout as the native
final slit shore. This is the local equality of the actual open faces. -/
public theorem retainedNativeSlitShore_isOn_iff
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (inUnit t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hLocal : ∀ x : ↥(closure Fine), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B x.val ι))
    (hCanonical : ∀ w, (P.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val)
    (d : K) (b : Bool) (hd : d.1.val < depth f) (t : I°) (S : Set M) :
    (R (keep d b hd) (inUnit t)).val.side.IsOn S ↔
      ∀ᶠ y in 𝓝 (F.refinedSlitParameter α data f d t).val,
        y ∈ F.refinedSlitSignedSide α p f d b → y ∈ S := by
  let x := F.refinedSlitParameter α data f d t
  let q := F.refinedSlitOpenEdgeLift α data hU hOutside f d b x
  have hR : (R (keep d b hd) (inUnit t)).val =
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal q := by
    exact (hCanonical (F.retainedBoundaryFineShore f depth α data edge L hRead (keep d b hd) _)).trans
      (congrArg (MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal)
        (hNative d b t))
  have hEq : B =ᶠ[𝓝 q.project.val] Fine :=
    F.eventuallyEq_prefixFace_finalFace_at_retained_openParameter f depth α data (keep d b hd).property t
  rw [hR,MaterialCutOpen.forgetCuts_isOn_iff_of_eventuallyEq
    (F.finalFace_subset_prefixFace f (depth f)) hLocal q hEq S]
  exact F.refinedSlitGermEquiv_isOn_iff α data hU hOutside f d x b S

local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

include data hU hOutside in
set_option maxHeartbeats 1200000 in
/-- Closure of the native normalized old and new signed shores at a
minimizing old-slit splice chart. Each selected old port and new port
is read with its actual physical endpoint flag. The chart signs select
the mixed pairs, and forgetting the new slit identifies just their
common coarse upper visit. The unchanged lower branches are injective. -/
public theorem oldSlitSplice_retained_nativeClosedPairs
    [T2Space M] {A : Set M}
    (hSub : B ⊆ A)
    (hLocal₀ : ∀ x : ↥(closure B), ∃ κ : Type, Nonempty (MaterialCenteredBankFamily A x.val κ))
    (hLift : ∀ s, Continuous (L s))
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (inUnit t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hLocal : ∀ x : ↥(closure Fine), ∃ κ : Type, Nonempty (MaterialCenteredBankFamily B x.val κ))
    (hCanonical : ∀ w, (P.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val)
    {x : ℂ} (hx : x ∈ (F.chart f).target)
    (hxB : (F.chart f).symm x ∈ closure B)
    {κ τ : Type}
    (C : MaterialCenteredBankFamily B ((F.chart f).symm x) κ)
    (D : MaterialCenteredBankFamily A ((F.chart f).symm x) τ)
    (e : OpenPartialHomeomorph M Plane) {δ : ℝ} (hδ : 0 < δ)
    (ha : (F.chart f).symm x ∈ e.source) (hTip : e ((F.chart f).symm x) = 0)
    (hTarget : e.target = slitTJunctionBox δ)
    (hAxis : ∀ q ∈ e.source, (e q).2 = 0 → q ∉ A)
    (hUpper : ∀ q ∈ e.source, 0 < (e q).2 → q ∈ A)
    (hPost : ∀ q ∈ e.source, 0 < (e q).2 → (q ∈ B ↔ (e q).1 ≠ 0))
    (hLower : ∀ q ∈ e.source, (e q).2 < 0 → (q ∈ B ↔ q ∈ A))
    {j k : Fin (F.cuts f).length} (hj : j.val < depth f) (hk : k.val < depth f)
    (hDir : ((F.cuts f)[j.val]).2 ≠ ((F.cuts f)[j.val]).1)
    (v : ℂ) (hAffine : ∀ z ∈ e.target, (F.chart f) (e.symm z) =
      x + z.1 • (((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1) + z.2 • v)
    (hOldAxis : ∀ q ∈ e.source, q ∈ F.path ⟨f,j⟩ '' (I : Set ℝ) → (e q).2 = 0)
    (hNewAxis : ∀ q ∈ e.source, q ∈ F.path ⟨f,k⟩ '' (I : Set ℝ) →
      (e q).1 = 0 ∧ 0 ≤ (e q).2)
    (oldChild : Bool → Fin (n (Sum.inr ⟨f,j⟩)))
    (newChild : Fin (n (Sum.inr ⟨f,k⟩))) (newEnd oldSign : Bool) (newSign : Bool → Bool)
    (hOldEnd : ∀ s : Bool, periodicEdgeEndpoint (Sum.elim α F.path) p (emb ⟨j,oldChild s⟩,!s) =
      (F.chart f).symm x)
    (hNewEnd : periodicEdgeEndpoint (Sum.elim α F.path) p (emb ⟨k,newChild⟩,newEnd) =
      (F.chart f).symm x)
    (hOldSign : ∀ s q, q ∈ e.source → q ∈ F.refinedSlitSignedSide α p f ⟨j,oldChild s⟩ oldSign →
      0 < (e q).2)
    (hNewSign : ∀ s q, q ∈ e.source → q ∈ F.refinedSlitSignedSide α p f ⟨k,newChild⟩ (newSign s) →
      (e q).1 ∈ rectangularChartHalf δ s) :
    let oldPort (s : Bool) := (keep ⟨j,oldChild s⟩ oldSign hj,!s)
    let newPort (s : Bool) := (keep ⟨k,newChild⟩ (newSign s) hk,newEnd)
    let Upper := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
    let Lower := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)
    ∃ old : MaterialCutOpen A, old.side.IsOn Upper ∧
      (∀ s, materialShoreEndpointAt R (oldPort s) = materialShoreEndpointAt R (newPort s)) ∧
      Injective (fun s ↦ materialShoreEndpointAt R (oldPort s)) ∧
      (∀ s, MaterialCutOpen.forgetCuts hSub hLocal₀ (materialShoreEndpointAt R (oldPort s)).val = old) ∧
      ∀ a b : MaterialCutOpen B, (MaterialCutOpen.forgetCuts hSub hLocal₀ a).side.IsOn Lower →
        (MaterialCutOpen.forgetCuts hSub hLocal₀ a = MaterialCutOpen.forgetCuts hSub hLocal₀ b ↔ a = b) := by
  intro oldPort newPort Upper Lower
  let a := (F.chart f).symm x
  let z : ↥(closure B) := ⟨a,hxB⟩
  let New (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ Ioo 0 δ)
  let OldRay (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ {0})
  let Out (port : _ × Bool) (t : I) := (slitDirectedEdgePath R port t).val
  let End (port : _ × Bool) := materialShoreEndpointAt R port
  let o (s : Bool) := Out (oldPort s)
  let m (s : Bool) := Out (newPort s)
  have hZero (port : _ × Bool) : Out port 0 = (End port).val := by
    rcases port with ⟨q,b⟩
    cases b <;> simp only [Out,End,slitDirectedEdgePath,materialShoreEndpointAt,ite_true,
      Bool.false_eq_true,ite_false,unitInterval.symm_zero]
  have hOpen (port : _ × Bool) (t : I°) :
      Out port (inUnit t) = (R port.1 (inUnit (materialShoreOutgoingParam port.2 t))).val := by
    rcases port with ⟨q,b⟩
    cases b
    · rfl
    · exact (congrArg (fun u ↦ (R q u).val) (openUnitParam_materialShoreOutgoingParam_true t)).symm
  have hCont (port : _ × Bool) : Continuous (Out port) := by
    rcases port with ⟨s,b⟩
    have h := continuous_subtype_val.comp
      (F.continuous_retainedBoundaryShoreLift f depth α data P edge L hRead hLift s)
    cases b
    · exact h
    · exact h.comp unitInterval.continuous_symm
  have hEnd (d : K) (s b : Bool) (hd : d.1.val < depth f)
      (he : periodicEdgeEndpoint Γ p (emb d,b) = a) :
      (Out (keep d s hd,b) 0).project.val = a := by
    rw [hZero]
    change (R (keep d s hd) (if b then 1 else 0)).val.project.val = a
    rw [F.retainedBoundaryShoreLift_project f depth α data P edge L hRead]
    cases b
    · exact (data.ends (emb d)).1.trans he
    · exact (data.ends (emb d)).2.trans he
  have hNearO (s : Bool) : ∀ᶠ t : I° in N₀, (o s (inUnit t)).project.val ∈ OldRay s := by
    have h := F.earlierSlit_refined_port_eventually_on_halfRay α data f j (oldChild s) (!s)
      hx (hOldEnd s) hDir e ha hTarget hOldAxis v hAffine
    filter_upwards [h] with t ht
    change (Out (oldPort s) (inUnit t)).project.val ∈ _
    rw [hOpen,F.retainedBoundaryShoreLift_project f depth α data P edge L hRead]
    change periodicGraphEdgePath Γ p (emb ⟨j,oldChild s⟩) (materialShoreOutgoingParam (!s) t).val ∈ OldRay s
    simpa only [Bool.not_not,OldRay] using ht
  have hOldOn (s : Bool) : ∀ᶠ t : I° in N₀, (o s (inUnit t)).project.val ∈ OldRay s ∧
      (o s (inUnit t)).side.IsOn Upper := by
    filter_upwards [hNearO s] with t ht
    refine ⟨ht,?_⟩
    let ts := materialShoreOutgoingParam (!s) t
    let q := F.refinedSlitParameter α data f ⟨j,oldChild s⟩ ts
    have hHalf : rectangularChartHalf δ s ⊆ Ioo (-δ) δ := by
      cases s
      · exact fun _ h ↦ ⟨h.1,h.2.trans hδ⟩
      · exact fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩
    have hSrc : q.val ∈ e.source := by
      rw [show q.val = (o s (inUnit t)).project.val from
        (F.retainedBoundaryShoreLift_project f depth α data P edge L hRead (oldPort s).1 (inUnit ts)).symm.trans
          (congrArg (fun z : MaterialCutOpen B ↦ z.project.val) (hOpen _ _).symm)]
      obtain ⟨w,hw,hwt⟩ := ht
      rw [← hwt]
      refine e.map_target (hTarget ▸ ⟨hHalf hw.1,?_⟩)
      rw [mem_singleton_iff.mp hw.2]
      exact ⟨neg_neg_of_pos hδ,hδ⟩
    rw [show o s (inUnit t) = _ from hOpen (oldPort s) t]
    apply (F.retainedNativeSlitShore_isOn_iff α data f depth hU hOutside L P hRead hNative hLocal
      hCanonical ⟨j,oldChild s⟩ oldSign hj ts Upper).mpr
    filter_upwards [e.open_source.mem_nhds hSrc] with y hy hs
    have hBox : e y ∈ slitTJunctionBox δ := hTarget ▸ e.map_source hy
    exact ⟨e y,⟨hBox.1,hOldSign s y hy hs,hBox.2.2⟩,e.left_inv hy⟩
  have hNewOn (s : Bool) : ∀ᶠ t : I° in N₀, (m s (inUnit t)).side.IsOn (New s) := by
    have hp : Tendsto inUnit N₀ (𝓝 (0 : I)) := tendsto_subtype_rng.mpr tendsto_comap
    have hPM : Tendsto (fun t : I° ↦ (m s (inUnit t)).project.val) N₀ (𝓝 a) :=
      hEnd ⟨k,newChild⟩ (newSign s) newEnd hk hNewEnd ▸
        (((continuous_subtype_val.comp MaterialCutOpen.continuous_project).comp
          (hCont (newPort s))).tendsto (0 : I)).comp hp
    filter_upwards [hPM.eventually (e.open_source.mem_nhds ha)] with t ht
    let ts := materialShoreOutgoingParam newEnd t
    let q := F.refinedSlitParameter α data f ⟨k,newChild⟩ ts
    have hq : q.val = (m s (inUnit t)).project.val :=
      (F.retainedBoundaryShoreLift_project f depth α data P edge L hRead (newPort s).1 (inUnit ts)).symm.trans
        (congrArg (fun z : MaterialCutOpen B ↦ z.project.val) (hOpen _ _).symm)
    have he : q.val ∈ e.source := hq.symm ▸ ht
    obtain ⟨hqPath,hqParam,_⟩ := F.refinedSlit_normalized_chart_path α data f k newChild (inUnit ts)
    have hqCut : q.val ∈ F.path ⟨f,k⟩ '' (I : Set ℝ) := ⟨_,hqParam,hqPath.symm⟩
    have hNewRay := hNewAxis q.val he hqCut
    have hPos : 0 < (e q.val).2 := by
      refine lt_of_le_of_ne hNewRay.2 (fun h ↦ ?_)
      have hsame : q.val = a := e.injOn he ha (by
        rw [hTip]
        exact Prod.ext hNewRay.1 h.symm)
      have heq : (inUnit ts) = (if newEnd then 1 else 0 : I) := by
        apply (data.embed (emb ⟨k,newChild⟩)).injective
        cases newEnd
        · exact hsame.trans ((data.ends (emb ⟨k,newChild⟩)).1.trans hNewEnd).symm
        · exact hsame.trans ((data.ends (emb ⟨k,newChild⟩)).2.trans hNewEnd).symm
      have htV := congrArg Subtype.val heq
      cases newEnd
      · exact ts.property.1.ne' htV
      · exact ts.property.2.ne htV
    rw [show m s (inUnit t) = _ from hOpen (newPort s) t]
    apply (F.retainedNativeSlitShore_isOn_iff α data f depth hU hOutside L P hRead hNative hLocal
      hCanonical ⟨k,newChild⟩ (newSign s) hk ts (New s)).mpr
    have hNearPos := (e.continuousAt he).snd.eventually (Ioi_mem_nhds hPos)
    filter_upwards [e.open_source.mem_nhds he,hNearPos] with y hy hp hs
    have hBox : e y ∈ slitTJunctionBox δ := hTarget ▸ e.map_source hy
    exact ⟨e y,⟨hNewSign s y hy hs,hp,hBox.2.2⟩,e.left_inv hy⟩
  obtain ⟨c,old,hInject,hReadEndpoints,hOn,hLowerIff⟩ :=
    MaterialCutOpen.oldSlitSplice_closed_endpoint_pairing (x := z) C D e hδ ha hTip hTarget
      hAxis hUpper hPost hLower hSub hLocal₀ o m (fun s ↦ hCont (oldPort s))
      (fun s ↦ hCont (newPort s))
      (fun s ↦ ⟨hEnd ⟨j,oldChild s⟩ oldSign (!s) hj (hOldEnd s),
        hEnd ⟨k,newChild⟩ (newSign s) newEnd hk hNewEnd⟩)
      hOldOn hNewOn
  have ho (s : Bool) : (End (oldPort s)).val = c s := (hZero (oldPort s)).symm.trans
    (hReadEndpoints s).2.1
  have hm (s : Bool) : (End (newPort s)).val = c s := (hZero (newPort s)).symm.trans
    (hReadEndpoints s).2.2.1
  refine ⟨old,hOn,fun s ↦ Subtype.ext ((ho s).trans (hm s).symm),?_,
    fun s ↦ (congrArg (MaterialCutOpen.forgetCuts hSub hLocal₀) (ho s)).trans
      (hReadEndpoints s).2.2.2,hLowerIff⟩
  intro s t h
  exact hInject ((ho s).symm.trans ((congrArg Subtype.val h).trans (ho t)))

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
