module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitSpliceSigns
public import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout

/-! # The actual normalized endpoint parameters of a straight slit splice -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Filter Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))
local notation "Plane" => ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
set_option quotPrecheck false in
local notation "Arc(" k ")" => (Sum.inr ⟨f,k⟩ : ι ⊕ F.Cut)
set_option quotPrecheck false in
local notation "Edge(" k "," j ")" => (Sigma.mk (Arc(k)) j : Σ i, Fin (n i))

include data in
/-- A port landing on the original start or end of an actual slit is
necessarily the correctly oriented first or last physical child. -/
public theorem refinedSlit_endpoint_flag_and_child_of_original_endpoint
    (k : Fin (F.cuts f).length) (l : Fin (n (Arc(k)))) (b c : Bool)
    (h : periodicEdgeEndpoint Γ p (Edge(k,l),c) = F.path ⟨f,k⟩ (if b then 1 else 0)) :
    c = b ∧ (if b then l.val+1 = n (Arc(k)) else l.val = 0) := by
  let i := Arc(k)
  let s : Fin (n i+1) := if c then l.succ else l.castSucc
  let r : I := if b then 1 else 0
  have hs : p i s ∈ I := data.node_mem_unitInterval i s
  have hPath : F.path ⟨f,k⟩ (p i s) = F.path ⟨f,k⟩ r.val := by
    cases c <;> cases b <;> exact h
  have hp : p i s = r.val := congrArg Subtype.val
    ((F.embedding f k).injective (a₁ := (⟨p i s,hs⟩ : I)) (a₂ := r) hPath)
  have hNode : s = if b then Fin.last (n i) else 0 := by
    apply (data.ordered i).2.1.injective
    cases b
    · exact hp.trans (data.ordered i).2.2.1.symm
    · exact hp.trans (data.ordered i).2.2.2.symm
  have hVal := congrArg Fin.val hNode
  have hL := l.isLt
  cases c <;> cases b <;> simp [s,i] at hVal ⊢ <;> omega

include data in
/-- The literal normalized path of a refined slit still reads as the
actual original affine material chord at the corresponding parameter. -/
public theorem refinedSlit_normalized_chart_path
    (k : Fin (F.cuts f).length) (l : Fin (n (Arc(k)))) (t : I) :
    let i := Arc(k)
    let s := lineMap (p i l.castSucc) (p i l.succ) t.val
    periodicGraphEdgePath Γ p (Edge(k,l)) t.val = F.path ⟨f,k⟩ s ∧
      s ∈ I ∧ (F.chart f) (periodicGraphEdgePath Γ p (Edge(k,l)) t.val) =
        lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 s := by
  intro i s
  have hL := data.node_mem_unitInterval i l.castSucc
  have hR := data.node_mem_unitInterval i l.succ
  have hS : s ∈ I := by
    have hLR : p i l.castSucc ≤ p i l.succ := ((data.ordered i).2.1 Fin.castSucc_lt_succ).le
    exact Icc_subset_Icc hL.1 hR.2 ((segment_eq_Icc hLR) ▸ lineMap_mem_segment ℝ _ _ t.property)
  exact ⟨rfl,hS,(F.chart f).right_inv (F.segment_target f k (lineMap_mem_segment ℝ _ _ hS))⟩

include data in
/-- Both original endpoints have the physical first or last child with
the indicated endpoint flag. -/
public theorem exists_refinedSlit_child_at_original_endpoint
    (k : Fin (F.cuts f).length) (b : Bool) :
    ∃ l : Fin (n (Arc(k))), (if b then l.val+1 = n (Arc(k)) else l.val = 0) ∧
      periodicEdgeEndpoint Γ p (Edge(k,l),b) = F.path ⟨f,k⟩ (if b then 1 else 0) := by
  let i := Arc(k)
  have hn : 0 < n i := (data.ordered i).1
  cases b
  · let l : Fin (n i) := ⟨0,hn⟩
    refine ⟨l,rfl,?_⟩
    change F.path ⟨f,k⟩ (p i l.castSucc) = F.path ⟨f,k⟩ 0
    rw [show l.castSucc = 0 from rfl,(data.ordered i).2.2.1]
  · let l : Fin (n i) := ⟨n i-1,by omega⟩
    have he : l.val+1 = n i := by change n i-1+1 = n i; omega
    refine ⟨l,he,?_⟩
    change F.path ⟨f,k⟩ (p i l.succ) = F.path ⟨f,k⟩ 1
    rw [show l.succ = Fin.last (n i) from Fin.ext he,(data.ordered i).2.2.2]

include data in
/-- An interior material mark on the original slit is the end of its
left child and the start of its right child in the actual subdivision. -/
public theorem exists_refinedSlit_adjacent_children_at_interior_mark
    (k : Fin (F.cuts f).length) {t : ℝ} (ht : t ∈ I°) (hMark : F.path ⟨f,k⟩ t ∈ V) :
    ∃ (l r : Fin (n (Arc(k)))), l.val+1 = r.val ∧
      periodicEdgeEndpoint Γ p (Edge(k,l),true) = F.path ⟨f,k⟩ t ∧
      periodicEdgeEndpoint Γ p (Edge(k,r),false) = F.path ⟨f,k⟩ t := by
  let i := Arc(k)
  have hCover : F.path ⟨f,k⟩ t ∈ Γ i '' (I : Set ℝ) :=
    mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  obtain ⟨j,s,hs,hsX⟩ := mem_iUnion.mp (data.cover i ▸ hCover)
  have hMin := data.node_mem_unitInterval i j.castSucc
  have hMax := data.node_mem_unitInterval i j.succ
  have hsI : s ∈ I := ⟨hMin.1.trans hs.1,hs.2.trans hMax.2⟩
  have hst : s = t := congrArg Subtype.val ((F.embedding f k).injective
    (a₁ := (⟨s,hsI⟩ : I)) (a₂ := (⟨t,Ioo_subset_Icc_self ht⟩ : I)) hsX)
  subst s
  have hNode : ∃ q : Fin (n i+1), p i q = t := by
    by_cases h₀ : t = p i j.castSucc
    · exact ⟨j.castSucc,h₀.symm⟩
    by_cases h₁ : t = p i j.succ
    · exact ⟨j.succ,h₁.symm⟩
    exact (disjoint_left.mp (data.avoids_marks (Edge(k,j)))
      ⟨t,⟨lt_of_le_of_ne hs.1 (Ne.symm h₀),lt_of_le_of_ne hs.2 h₁⟩,rfl⟩ hMark).elim
  obtain ⟨q,hq⟩ := hNode
  have hq₀ : q ≠ 0 := fun h ↦ ht.1.ne ((data.ordered i).2.2.1.symm.trans (h ▸ hq))
  have hq₁ : q ≠ Fin.last (n i) := fun h ↦ ht.2.ne (hq.symm.trans (h.symm ▸ (data.ordered i).2.2.2))
  have hqPos : 0 < q.val := Nat.pos_of_ne_zero fun he ↦ hq₀ (Fin.ext he)
  have hqLt : q.val < n i := by
    have hh := q.isLt
    have hn : q.val ≠ n i := fun he ↦ hq₁ (Fin.ext he)
    omega
  let l : Fin (n i) := ⟨q.val-1,by omega⟩
  let r : Fin (n i) := ⟨q.val,hqLt⟩
  have hL : l.val+1 = q.val := by change q.val-1+1 = q.val; omega
  refine ⟨l,r,hL,?_,?_⟩
  · change F.path ⟨f,k⟩ (p i l.succ) = F.path ⟨f,k⟩ t
    rw [show l.succ = q from Fin.ext hL,hq]
  · change F.path ⟨f,k⟩ (p i r.castSucc) = F.path ⟨f,k⟩ t
    rw [show r.castSucc = q from Fin.ext rfl,hq]

private theorem outgoing_param_tendsto_for_splice (b : Bool) :
    Tendsto (fun t : I° ↦ MaterialCutOpen.openUnitParam (materialShoreOutgoingParam b t)) N₀
      (𝓝 (if b then 1 else 0 : I)) := by
  have h₀ : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : I)) :=
    tendsto_subtype_rng.mpr tendsto_comap
  cases b
  · exact h₀
  · simp only [ite_true,openUnitParam_materialShoreOutgoingParam_true]
    have h := (unitInterval.symmHomeomorph.continuous.tendsto (0 : I)).comp h₀
    change Tendsto (fun t ↦ unitInterval.symm (MaterialCutOpen.openUnitParam t)) N₀
      (𝓝 (unitInterval.symm (0 : I))) at h
    rwa [unitInterval.symm_zero] at h

include data in
/-- The outgoing parameter of a genuine old child is eventually on the
old half-ray pointed to by its endpoint flag. In the affine chart a
start flag points right and an end flag points left. -/
public theorem earlierSlit_refined_port_eventually_on_halfRay
    (k : Fin (F.cuts f).length) (l : Fin (n (Arc(k)))) (b : Bool)
    {x : ℂ} (hx : x ∈ (F.chart f).target)
    (hEnd : periodicEdgeEndpoint Γ p (Edge(k,l),b) = (F.chart f).symm x)
    (hDir : ((F.cuts f)[k.val]).2 ≠ ((F.cuts f)[k.val]).1)
    (e : OpenPartialHomeomorph M Plane) {δ : ℝ}
    (hBase : (F.chart f).symm x ∈ e.source) (hTarget : e.target = slitTJunctionBox δ)
    (hAxis : ∀ q ∈ e.source, q ∈ F.path ⟨f,k⟩ '' (I : Set ℝ) → (e q).2 = 0)
    (v : ℂ) (hAffine : ∀ z ∈ e.target, (F.chart f) (e.symm z) =
      x + z.1 • (((F.cuts f)[k.val]).2 - ((F.cuts f)[k.val]).1) + z.2 • v) :
    ∀ᶠ t : I° in N₀,
      periodicGraphEdgePath Γ p (Edge(k,l)) (materialShoreOutgoingParam b t).val ∈
        e.symm '' (rectangularChartHalf δ (!b) ×ˢ {0}) := by
  let i := Arc(k)
  let w := ((F.cuts f)[k.val]).2 - ((F.cuts f)[k.val]).1
  let s₀ : I := if b then 1 else 0
  let base := lineMap (p i l.castSucc) (p i l.succ) s₀.val
  let u (t : I°) := MaterialCutOpen.openUnitParam (materialShoreOutgoingParam b t)
  let q (t : I°) := periodicGraphEdgePath Γ p (Edge(k,l)) (u t).val
  have hProj : periodicGraphEdgePath Γ p (Edge(k,l)) s₀.val = (F.chart f).symm x := by
    cases b
    · exact (data.ends (Edge(k,l))).1.trans hEnd
    · exact (data.ends (Edge(k,l))).2.trans hEnd
  have hNear := (hProj ▸ ((data.embed (Edge(k,l))).continuous.tendsto s₀).comp
    (outgoing_param_tendsto_for_splice b) : Tendsto q N₀ (𝓝 ((F.chart f).symm x)))
  have hLine : lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 base = x :=
    (F.refinedSlit_normalized_chart_path α data f k l s₀).2.2.symm.trans
      ((congrArg (F.chart f) hProj).trans ((F.chart f).right_inv hx))
  filter_upwards [hNear.eventually (e.open_source.mem_nhds hBase)] with t ht
  let r := lineMap (p i l.castSucc) (p i l.succ) (u t).val
  obtain ⟨hPath,hR,hChart⟩ := F.refinedSlit_normalized_chart_path α data f k l (u t)
  have hZero : (e (q t)).2 = 0 := hAxis _ ht ⟨r,hR,hPath.symm⟩
  have hBox : e (q t) ∈ slitTJunctionBox δ := hTarget ▸ e.map_source ht
  have hAffine' := hAffine (e (q t)) (e.map_source ht)
  rw [e.left_inv ht,hZero,zero_smul,add_zero] at hAffine'
  have hSlope : (e (q t)).1 = r-base := by
    apply smul_left_injective ℝ (sub_ne_zero.mpr hDir)
    change (e (q t)).1 • w = (r-base) • w
    have hDelta : lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 r -
        lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 base = (r-base) • w := by
      simp only [lineMap_apply_module',w,sub_smul]
      abel
    rw [← hDelta,hLine,← hChart]
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hAffine'.symm))
  refine ⟨e (q t),⟨?_,hZero⟩,e.left_inv ht⟩
  have hLR : p i l.castSucc < p i l.succ := (data.ordered i).2.1 Fin.castSucc_lt_succ
  have hRin : r ∈ Ioo (p i l.castSucc) (p i l.succ) := by
    rw [← openSegment_eq_Ioo hLR]
    exact lineMap_mem_openSegment ℝ _ _ (materialShoreOutgoingParam b t).property
  cases b
  · have hb : base = p i l.castSucc := lineMap_apply_zero _ _
    exact ⟨by rw [hSlope,hb]; exact sub_pos.mpr hRin.1,hBox.1.2⟩
  · have hb : base = p i l.succ := lineMap_apply_one _ _
    exact ⟨hBox.1.1,by rw [hSlope,hb]; exact sub_neg.mpr hRin.2⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
