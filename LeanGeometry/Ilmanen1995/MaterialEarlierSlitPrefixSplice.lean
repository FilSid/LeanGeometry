module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitNativeClosedPairs
public import LeanGeometry.Ilmanen1995.MaterialOldSlitSpliceSignReadout
public import LeanGeometry.Ilmanen1995.MaterialOldSlitCoarseBranches
public import LeanGeometry.Ilmanen1995.MaterialPrefixInternalCatalogLimits
public import LeanGeometry.Ilmanen1995.MaterialPrefixStepShoreLabels

/-! # Exact mixed port pairs at an actual old-slit splice -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Filter Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
  [Finite ι] {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
  (hMin : PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))

local notation "Γ" => Sum.elim α F.path
local notation "K" => MaterialFaceSlitFamily.RefinedSlitIndex F (n := n) f
local notation "Edge" => Σ i, Fin (n i)
set_option quotPrecheck false in
local notation "emb" => fun d : K ↦ (⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Edge)
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α p f
local notation "edge" => fun s : Shore ↦ Sigma.fst s
local notation "Full" => MaterialFaceSlitFamily.finalFace F f
set_option quotPrecheck false in
local notation "Port(" a ")" =>
  MaterialFaceSlitFamily.RetainedBoundaryShore F (fun _ ↦ a) edge × Bool

omit [T2Space M] [LocallyConnectedSpace M] [Finite (ConnectedComponents ↥U)] in
private theorem chord_ends_ne (k : Fin (F.cuts f).length) :
    ((F.cuts f)[k.val]).2 ≠ ((F.cuts f)[k.val]).1 := by
  intro h
  have a : F.path ⟨f,k⟩ 0 = F.path ⟨f,k⟩ 1 := by
    change (F.chart f).symm (lineMap _ _ (0 : ℝ)) = (F.chart f).symm (lineMap _ _ (1 : ℝ))
    rw [lineMap_apply_zero,lineMap_apply_one,h]
  exact zero_ne_one (congrArg Subtype.val ((F.embedding f k).injective (a₁ := (0 : I)) (a₂ := (1 : I)) a))

omit [T2Space M] [LocallyConnectedSpace M] [Finite (ConnectedComponents ↥U)] in
private theorem earlier_chord_nonparallel {j k : Fin (F.cuts f).length} (hjk : j < k)
    {x y : ℂ} (b : Bool) (hDir : (F.cuts f)[k.val] = if b then (y,x) else (x,y))
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2) (z : ℝ) :
    y-x ≠ z • (((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1) := by
  let L := F.cuts f
  let old := L[j.val]
  have he : old ∈ L.take k.val := List.mem_take_iff_getElem.mpr ⟨j.val,lt_min hjk j.isLt,rfl⟩
  have hList : L = L.take k.val ++ L[k.val] :: L.drop (k.val+1) := by
    symm
    calc
      _ = L.take k.val ++ L.drop k.val :=
        congrArg (L.take k.val ++ ·) (List.drop_eq_getElem_cons k.isLt).symm
      _ = L := List.take_append_drop _ _
  have hChain : ProperPlanarCrosscutChain
      (F.chart f '' connectedComponentIn U (F.representative f).val)
      (L.take k.val ++ L[k.val] :: L.drop (k.val+1)) :=
    hList ▸ (show ProperPlanarCrosscutChain _ L from F.chain f)
  cases b
  · have hD : L[k.val] = (x,y) := hDir
    rw [hD] at hChain
    exact hChain.nonparallel_of_earlier_open_contact old he ⟨left_mem_segment ℝ x y,hx⟩ z
  · have hD : L[k.val] = (y,x) := hDir
    rw [hD] at hChain
    intro h
    apply hChain.nonparallel_of_earlier_open_contact old he ⟨right_mem_segment ℝ y x,hx⟩ (-z)
    rw [neg_smul,← h,neg_sub]

variable (L : F.RefinedBoundaryOpenShore α p f → Icc (0 : ℝ) 1 →
  ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (hRead : ∀ s t, (L s t).val.project.val =
    periodicGraphEdgePath (Sum.elim α F.path) p s.1 t.val)

include data hU hOutside hMin in
set_option maxHeartbeats 1600000 in
/-- The true old-slit contact of the next minimizing cut selects the
two old flags, matches each to the corresponding signed extreme child
of the new slit, and preserves every different old visit over that same
physical contact. The two old flags exhaust the split coarse visit. -/
public theorem exists_earlierSlit_prefix_splice_ports
    (hL : ∀ s, Continuous (L s))
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hMarks : F.endpoints ⊆ V)
    {j k : Fin (F.cuts f).length} (hjk : j < k)
    (b : Bool) {x y : ℂ} (hDir : (F.cuts f)[k.val] = if b then (y,x) else (x,y))
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2)
    (P₀ : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f k.val) (F.finalFace f)
      ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier (fun _ ↦ k.val)))
    (P₁ : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (k.val+1)) (F.finalFace f)
      ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier (fun _ ↦ k.val+1)))
    (hLocal₀ : ∀ w : ↥(closure Full), ∃ κ : Type,
      Nonempty (MaterialCenteredBankFamily (F.prefixFace f k.val) w.val κ))
    (hLocal₁ : ∀ w : ↥(closure Full), ∃ κ : Type,
      Nonempty (MaterialCenteredBankFamily (F.prefixFace f (k.val+1)) w.val κ))
    (hCanonical₀ : ∀ w, (P₀.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f k.val) hLocal₀ w.val.val)
    (hCanonical₁ : ∀ w, (P₁.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f (k.val+1)) hLocal₁ w.val.val) :
    let R₀ := F.retainedBoundaryShoreLift f (fun _ ↦ k.val) α data P₀ edge L hRead
    let R₁ := F.retainedBoundaryShoreLift f (fun _ ↦ k.val+1) α data P₁ edge L hRead
    let carry := fun u : Port(k.val) ↦ (F.retainedBoundaryShoreStepEmbedding f α p k.val u.1,u.2)
    ∃ (old : Bool → Port(k.val)) (newChild : Fin (n (Sum.inr ⟨f,k⟩))) (oldSign : Bool)
      (newSign : Bool → Bool) (c : ↥(MaterialCutOpen.boundary (F.prefixFace f k.val))),
      (c.val.project.val = (F.chart f).symm x) ∧
      (if b then newChild.val+1 = n (Sum.inr ⟨f,k⟩) else newChild.val = 0) ∧
      (∀ s, (old s).1.val.1.1 = Sum.inr ⟨f,j⟩ ∧ (old s).1.val.2.val = some oldSign ∧ (old s).2 = !s) ∧
      (∀ u, materialShoreEndpointAt R₀ u = c ↔ u ∈ range old) ∧
      (∀ s, materialShoreEndpointAt R₁ (carry (old s)) =
        materialShoreEndpointAt R₁ (F.newSlitRetainedBoundaryShore f α p k (newSign s) newChild,b)) ∧
      Injective (fun s ↦ materialShoreEndpointAt R₁ (carry (old s))) ∧
      ∀ u v, (materialShoreEndpointAt R₀ u).val.project.val = (F.chart f).symm x →
        materialShoreEndpointAt R₀ u ≠ c →
        (materialShoreEndpointAt R₀ u = materialShoreEndpointAt R₀ v ↔
          materialShoreEndpointAt R₁ (carry u) = materialShoreEndpointAt R₁ (carry v)) := by
  classical
  intro R₀ R₁ carry
  let A := F.prefixFace f k.val
  let B := F.prefixFace f (k.val+1)
  let a := (F.chart f).symm x
  have hd : (x,y) = (F.cuts f)[k.val] ∨ (y,x) = (F.cuts f)[k.val] := by
    cases b
    · exact Or.inl hDir.symm
    · exact Or.inr hDir.symm
  have hX : x ∈ (F.chart f).target := F.segment_target f j (openSegment_subset_segment ℝ _ _ hx)
  have hNewX : F.path ⟨f,k⟩ (if b then 1 else 0) = a := by
    cases b
    · change (F.chart f).symm (lineMap _ _ (0 : ℝ)) = a
      rw [show (F.cuts f)[k.val] = (x,y) from hDir,lineMap_apply_zero]
    · change (F.chart f).symm (lineMap _ _ (1 : ℝ)) = a
      rw [show (F.cuts f)[k.val] = (y,x) from hDir,lineMap_apply_one]
  have hMark : a ∈ V := hMarks ⟨(⟨f,k⟩,b),hNewX⟩
  obtain ⟨t,ht,htX⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hx
  have htA : F.path ⟨f,j⟩ t = a := congrArg (F.chart f).symm htX
  obtain ⟨l,r,_,hl,hr⟩ := F.exists_refinedSlit_adjacent_children_at_interior_mark α data f j ht (htA.symm ▸ hMark)
  obtain ⟨newChild,hNewChild,hNEnd⟩ := F.exists_refinedSlit_child_at_original_endpoint α data f k b
  let oldChild (s : Bool) := if s then r else l
  have hOldEnd (s : Bool) : periodicEdgeEndpoint Γ p (emb ⟨j,oldChild s⟩,!s) = a := by
    cases s
    · exact hl.trans htA
    · exact hr.trans htA
  have hNonpar := F.earlier_chord_nonparallel f hjk b hDir hx
  have hY : y ≠ x := fun he ↦ hNonpar 0 (by simp [he])
  have hJ := F.chord_ends_ne f j
  obtain ⟨e,δ,hδ,ha,hTip,hTarget,hAffine,hGeom⟩ :=
    F.exists_material_earlier_slit_splice_chart hU f hMin hjk hd hx
  obtain ⟨oldSign,newSign,_,_,hOldSign,hNewSign⟩ :=
    F.oldSlitSplice_signed_bank_readout α data f hx (hd.imp Eq.symm Eq.symm) hJ hY hNonpar e hTarget hAffine
  let old (s : Bool) : Port(k.val) :=
    (F.retainedNativeSlitShore α (p := p) f (fun _ ↦ k.val) ⟨j,oldChild s⟩ oldSign hjk,!s)
  have hC : IsOpen (connectedComponentIn U (F.representative f).val) := hU.connectedComponentIn
  have hInterior : a ∈ connectedComponentIn U (F.representative f).val := F.interior_face f j (mem_image_of_mem _ hx)
  have hxC : a ∈ closure Full := (F.closure_finalFace f hC).symm ▸ subset_closure hInterior
  have hxB : a ∈ closure B := (F.closure_prefixFace f _ hC).symm ▸ subset_closure hInterior
  have hxA : a ∈ closure A := (F.closure_prefixFace f _ hC).symm ▸ subset_closure hInterior
  have hClosure : closure B = closure Full :=
    (F.closure_prefixFace f (k.val+1) hC).trans (F.closure_finalFace f hC).symm
  have hLocal₁₀ (z : ↥(closure B)) :
      ∃ κ : Type, Nonempty (MaterialCenteredBankFamily A z.val κ) :=
    hLocal₀ ⟨z.val,hClosure ▸ z.property⟩
  obtain ⟨κ,⟨C⟩⟩ := hLocal₁ ⟨a,hxC⟩
  obtain ⟨τ,⟨D⟩⟩ := hLocal₀ ⟨a,hxC⟩
  have hSub : B ⊆ A := F.prefixFace_mono f (Nat.le_succ _)
  let q := MaterialCutOpen.forgetCuts hSub hLocal₁₀
  have hAxis (z : M) (hz : z ∈ e.source) (he : (e z).2 = 0) : z ∉ A :=
    fun h ↦ h.2 (mem_iUnion.mpr ⟨⟨j,hjk⟩,(hGeom z hz).2.2.2.1.mpr he⟩)
  have hUpper (z : M) (hz : z ∈ e.source) := (hGeom z hz).1
  have hPost (z : M) (hz : z ∈ e.source) (hp : 0 < (e z).2) : z ∈ B ↔ (e z).1 ≠ 0 := by
    change z ∈ F.prefixFace f (k.val+1) ↔ _
    rw [F.prefixFace_succ_eq_sdiff f k]
    exact (hGeom z hz).2.1 hp
  have hLower (z : M) (hz : z ∈ e.source) (hp : (e z).2 < 0) : z ∈ B ↔ z ∈ A := by
    change z ∈ F.prefixFace f (k.val+1) ↔ _
    rw [F.prefixFace_succ_eq_sdiff f k]
    exact (hGeom z hz).2.2.1 hp.le
  have hNativePairs := F.oldSlitSplice_retained_nativeClosedPairs α data f (fun _ ↦ k.val+1)
    hU hOutside L P₁ hRead hSub hLocal₁₀ hL hNative hLocal₁ hCanonical₁ hX hxB C D
    e hδ ha hTip hTarget hAxis hUpper hPost hLower ((show j.val < k.val from hjk).trans (Nat.lt_succ_self _))
    (Nat.lt_succ_self _) hJ (y-x) hAffine
    (fun z hz ↦ (hGeom z hz).2.2.2.1.mp) (fun z hz ↦ (hGeom z hz).2.2.2.2.mp)
    oldChild newChild b oldSign newSign hOldEnd (hNEnd.trans hNewX)
    (fun s z hz ↦ (hOldSign (oldChild s) z hz).mp) (fun s z hz ↦ (hNewSign newChild s z hz).mp)
  obtain ⟨c,hUp,hPairs,hDistinct,hCoarsen,hUnchanged⟩ := hNativePairs
  have hCarry (u : Port(k.val)) :
      q (materialShoreEndpointAt R₁ (carry u)).val = (materialShoreEndpointAt R₀ u).val := by
    let t : I := if u.2 then 1 else 0
    have hc₁ := hCanonical₁ (F.retainedBoundaryFineShore f (fun _ ↦ k.val+1) α data edge L hRead
      (carry u).1 t)
    have hc₀ := hCanonical₀ (F.retainedBoundaryFineShore f (fun _ ↦ k.val) α data edge L hRead u.1 t)
    exact (congrArg q hc₁).trans ((MaterialCutOpen.forgetCuts_comp_apply hSub
      (F.finalFace_subset_prefixFace f (k.val+1)) hLocal₁₀ hLocal₁ hLocal₀ (L u.1.val t).val).trans hc₀.symm)
  let z₀ := materialShoreEndpointAt R₀ (old false)
  have hc (s : Bool) : (materialShoreEndpointAt R₀ (old s)).val = c :=
    (hCarry (old s)).symm.trans (hCoarsen s)
  have hPairs₀ (s : Bool) : materialShoreEndpointAt R₀ (old s) = z₀ :=
    Subtype.ext ((hc s).trans (hc false).symm)
  have hProj₀ : z₀.val.project.val = a := by
    change (R₀ (old false).1 1).val.project.val = a
    rw [F.retainedBoundaryShoreLift_project f (fun _ ↦ k.val) α data P₀ edge L hRead]
    exact (data.ends (emb ⟨j,oldChild false⟩)).2.trans (hOldEnd false)
  have hVertex : z₀.val.project.val ∈ periodicGraphVertices Γ p :=
    hProj₀.symm ▸ ⟨(emb ⟨j,oldChild false⟩,true),hOldEnd false⟩
  obtain ⟨E⟩ := F.exists_retainedInternalCatalog_endpoint_equiv α data f (fun _ ↦ k.val)
    hU hOutside L P₀ hRead hNative hLocal₀ hCanonical₀ hL (F.isOpen_prefixFace f hU _) hMarks z₀
    (hProj₀.symm ▸ connectedComponentIn_subset _ _ hInterior) hVertex
  let into (s : Bool) : {u : Port(k.val) // materialShoreEndpointAt R₀ u = z₀} :=
    ⟨old s,hPairs₀ s⟩
  have hInto : Injective into := by
    intro s t h
    have he := congrArg (fun u : {u : Port(k.val) // materialShoreEndpointAt R₀ u = z₀} ↦ u.val.2) h
    change Bool.not s = Bool.not t at he
    simpa only [Bool.not_not] using congrArg Bool.not he
  have hOnto : Surjective into := by
    have h := Finite.surjective_of_injective (E.symm.injective.comp hInto)
    intro z
    obtain ⟨s,hs⟩ := h (E.symm z)
    exact ⟨s,E.symm.injective hs⟩
  refine ⟨old,newChild,oldSign,newSign,z₀,hProj₀,hNewChild,fun _ ↦ ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro u
    exact ⟨fun h ↦ by
      obtain ⟨s,hs⟩ := hOnto ⟨u,h⟩
      exact ⟨s,congrArg Subtype.val hs⟩,
      fun ⟨s,hs⟩ ↦ hs ▸ hPairs₀ s⟩
  · intro s
    have hNewLabel : F.newSlitRetainedBoundaryShore f α p k (newSign s) newChild =
        F.retainedNativeSlitShore α (p := p) f (fun _ ↦ k.val+1) ⟨k,newChild⟩ (newSign s)
          (Nat.lt_succ_self _) :=
      Subtype.ext (F.newSlitRetainedBoundaryShore_val f α p k (newSign s) newChild)
    rw [hNewLabel]
    exact hPairs s
  · exact hDistinct
  · have hClass := MaterialCutOpen.oldSlitSplice_coarse_branch_classification (B := B)
      ⟨a,hxA⟩ D e hδ ha hTip hTarget hAxis hUpper hPost hSub
    obtain ⟨g,_,hClass⟩ := hClass
    intro u v hu hun
    have hcA : c.project.val = a :=
      (congrArg (fun z : MaterialCutOpen A ↦ z.project.val) (hc false)).symm.trans hProj₀
    have hLowerVisit (w w' : MaterialCutOpen A) (hw : w.project.val = a)
        (hw' : w'.project.val = a) (hne : w ≠ w')
        (hup : w'.side.IsOn (e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ))) :
        w.side.IsOn (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)) := by
      rcases w with ⟨wP,wS⟩
      rcases w' with ⟨w'P,w'S⟩
      have hP : wP = (⟨a,hxA⟩ : ↥(closure A)) := Subtype.ext hw
      have hP' : w'P = (⟨a,hxA⟩ : ↥(closure A)) := Subtype.ext hw'
      subst wP w'P
      exact (hClass wS).2.mpr fun he ↦
        hne (congrArg (MaterialCutOpen.mk _) (he.trans ((hClass w'S).1.mp hup).symm))
    have huNe : (materialShoreEndpointAt R₀ u).val ≠ c :=
      fun he ↦ hun (Subtype.ext (he.trans (hc false).symm))
    have hOn := hLowerVisit (materialShoreEndpointAt R₀ u).val c hu hcA huNe hUp
    have hOnQ : (q (materialShoreEndpointAt R₁ (carry u)).val).side.IsOn
        (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)) := by
      rw [hCarry u]
      exact hOn
    have hIff := hUnchanged (materialShoreEndpointAt R₁ (carry u)).val
      (materialShoreEndpointAt R₁ (carry v)).val hOnQ
    exact ⟨fun h ↦ Subtype.ext (hIff.mp ((hCarry u).trans ((congrArg Subtype.val h).trans (hCarry v).symm))),
      fun h ↦ Subtype.ext ((hCarry u).symm.trans
        ((congrArg (fun z : ↥(MaterialCutOpen.boundary B) ↦ q z.val) h).trans (hCarry v)))⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
