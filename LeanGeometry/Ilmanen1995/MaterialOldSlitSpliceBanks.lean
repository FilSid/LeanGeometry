module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitSpliceChart

/-! # Actual old-slit shore pairing in a material prefix -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "Plane" => ℝ × ℝ

private theorem cutWindow_component_eq {M : Type*} [TopologicalSpace M]
    {D K R : Set M} {x : M} (hx : x ∈ K) (hKD : K ⊆ D)
    (hOpen : IsOpen K) (hR : IsOpen R) (hConn : IsConnected K)
    (hCover : D ⊆ K ∪ R) (hDis : Disjoint K R) :
    connectedComponentIn D x = K := by
  have hSub : connectedComponentIn D x ⊆ K ∪ R :=
    (connectedComponentIn_subset D x).trans hCover
  have hCases := isPreconnected_iff_subset_of_disjoint.mp
    (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn D x))
      K R hOpen hR hSub (by rw [hDis.inter_eq,inter_empty])
  exact (hCases.resolve_right (fun h ↦ disjoint_left.mp hDis hx
    (h (mem_connectedComponentIn (hKD hx))))).antisymm
    (hConn.isPreconnected.subset_connectedComponentIn hx hKD)

/-- In the same material chart the old upper bank is one genuine local
connected component and the new upper banks are two. A punctured old ray
selects exactly its matching new bank, while the inward slit ray has both
new banks. The opposite half is immaterial to these incidence claims. -/
public theorem oldSlitSplice_local_shore_pairing
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    {A B : Set M} {δ : ℝ} (hδ : 0 < δ) (hTarget : e.target = slitTJunctionBox δ)
    (hAxis : ∀ q ∈ e.source, (e q).2 = 0 → q ∉ A)
    (hUpper : ∀ q ∈ e.source, 0 < (e q).2 → q ∈ A)
    (hPost : ∀ q ∈ e.source, 0 < (e q).2 → (q ∈ B ↔ (e q).1 ≠ 0))
    (hBA : B ⊆ A) :
    let Old := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
    let New (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ Ioo 0 δ)
    let OldRay (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ {0})
    let NewRay := e.symm '' (({0} : Set ℝ) ×ˢ Ioo 0 δ)
    (∀ x ∈ Old, connectedComponentIn (e.source ∩ A) x = Old) ∧
    (∀ s x, x ∈ New s → connectedComponentIn (e.source ∩ B) x = New s) ∧
    (∀ s, New s ⊆ Old) ∧ (∀ s, OldRay s ⊆ closure Old) ∧
    (∀ s t q, q ∈ OldRay s → (q ∈ closure (New t) ↔ t = s)) ∧
    (∀ s, NewRay ⊆ closure (New s)) := by
  intro Old New OldRay NewRay
  have hBox (z : M) (hz : z ∈ e.source) : e z ∈ slitTJunctionBox δ :=
    hTarget ▸ e.map_source hz
  have hPosI : Ioo (0 : ℝ) δ ⊆ Ioo (-δ) δ :=
    fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩
  have hNegI : Ioo (-δ) (0 : ℝ) ⊆ Ioo (-δ) δ :=
    fun _ h ↦ ⟨h.1,h.2.trans hδ⟩
  let Lower := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)
  have hLoT : Ioo (-δ) δ ×ˢ Ioo (-δ) 0 ⊆ e.target := by
    rw [hTarget]
    exact prod_mono Subset.rfl hNegI
  have hOldT : Ioo (-δ) δ ×ˢ Ioo 0 δ ⊆ e.target := by
    rw [hTarget]
    exact prod_mono Subset.rfl hPosI
  have hOpL : IsOpen Lower := e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hLoT
  have hOp : IsOpen Old := e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hOldT
  have hCon : IsConnected Old :=
    ((isConnected_Ioo (neg_lt_self hδ)).prod (isConnected_Ioo hδ)).image _
      (e.continuousOn_symm.mono hOldT)
  have hReadO (z : M) : z ∈ Old ↔ z ∈ e.source ∧ 0 < (e z).2 := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨e.map_target (hOldT hw),?_⟩
      rw [e.right_inv (hOldT hw)]
      exact hw.2.1
    · rintro ⟨hz,h⟩
      exact ⟨e z,⟨(hBox z hz).1,h,(hBox z hz).2.2⟩,e.left_inv hz⟩
  have hReadL (z : M) : z ∈ Lower ↔ z ∈ e.source ∧ (e z).2 < 0 := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨e.map_target (hLoT hw),?_⟩
      rw [e.right_inv (hLoT hw)]
      exact hw.2.2
    · rintro ⟨hz,h⟩
      exact ⟨e z,⟨(hBox z hz).1,(hBox z hz).2.1,h⟩,e.left_inv hz⟩
  have hUL : Disjoint Old Lower := disjoint_left.mpr fun z hz hL ↦
    (not_lt_of_ge ((hReadO z).mp hz).2.le) ((hReadL z).mp hL).2
  have hBefore : e.source ∩ A ⊆ Old ∪ Lower := by
    rintro z ⟨hz,hzA⟩
    rcases lt_or_gt_of_ne (fun hz₀ ↦ hAxis z hz hz₀ hzA) with h | h
    · exact Or.inr ((hReadL z).mpr ⟨hz,h⟩)
    · exact Or.inl ((hReadO z).mpr ⟨hz,h⟩)
  have hOldSub : Old ⊆ e.source ∩ A := by
    intro z hz
    obtain ⟨hS,hp⟩ := (hReadO z).mp hz
    exact ⟨hS,hUpper z hS hp⟩
  obtain ⟨hOpened,hDis,_⟩ := rectangularChart_quadrants e hδ hTarget
  obtain ⟨_,_,hReadRay,hInc⟩ := rectangularChart_rays_border_quadrants e hδ hTarget
  have hHalf (s : Bool) : rectangularChartHalf δ s ⊆ Ioo (-δ) δ := by
    cases s
    · exact hNegI
    · exact hPosI
  have hNewSub (s : Bool) : New s ⊆ Old := image_mono (prod_mono (hHalf s) Subset.rfl)
  have hSame (s : Bool) : Disjoint (New s) (New (!s)) :=
    hDis (fun h : (s,true) = (!s,true) ↦ by cases s <;> cases congrArg Prod.fst h)
  have hNT (s : Bool) : rectangularChartHalf δ s ×ˢ Ioo 0 δ ⊆ e.target :=
    (prod_mono (hHalf s) Subset.rfl).trans hOldT
  have hReadN (s : Bool) (z : M) :
      z ∈ New s ↔ z ∈ e.source ∧ (e z).1 ∈ rectangularChartHalf δ s ∧ 0 < (e z).2 := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨e.map_target (hNT s hw),?_⟩
      rw [e.right_inv (hNT s hw)]
      exact ⟨hw.1,hw.2.1⟩
    · rintro ⟨hz,hs,hp⟩
      exact ⟨e z,⟨hs,hp,(hBox z hz).2.2⟩,e.left_inv hz⟩
  have hNewA (s : Bool) : New s ⊆ e.source ∩ B := by
    intro z hz
    obtain ⟨hs,ht,hp⟩ := (hReadN s z).mp hz
    refine ⟨hs,(hPost z hs hp).mpr ?_⟩
    cases s
    · exact ne_of_lt (show (e z).1 ∈ Ioo (-δ) 0 from ht).2
    · exact ne_of_gt (show (e z).1 ∈ Ioo 0 δ from ht).1
  have hAfter (s : Bool) : e.source ∩ B ⊆ New s ∪ (Lower ∪ New (!s)) := by
    rintro z ⟨hz,hzB⟩
    rcases hBefore ⟨hz,hBA hzB⟩ with h | h
    · have hp := ((hReadO z).mp h).2
      have hn := (hPost z hz hp).mp hzB
      have hb := (hBox z hz).1
      rcases lt_or_gt_of_ne hn with hn | hp'
      · have hN := (hReadN false z).mpr ⟨hz,⟨hb.1,hn⟩,hp⟩
        cases s
        · exact Or.inl hN
        · exact Or.inr (Or.inr hN)
      · have hN := (hReadN true z).mpr ⟨hz,⟨hp',hb.2⟩,hp⟩
        cases s
        · exact Or.inr (Or.inr hN)
        · exact Or.inl hN
    · exact Or.inr (Or.inl h)
  refine ⟨fun x hx ↦ cutWindow_component_eq hx hOldSub hOp hOpL hCon hBefore hUL,
    ?_,hNewSub,?_,?_,?_⟩
  · intro s z hz
    exact cutWindow_component_eq hz (hNewA s) (hOpened (s,true)).1
      (hOpL.union (hOpened (!s,true)).1) (hOpened (s,true)).2 (hAfter s)
      (disjoint_union_right.mpr ⟨hUL.mono_left (hNewSub s),hSame s⟩)
  · intro s
    exact (hInc s true).2.trans (closure_mono (hNewSub s))
  · intro s t q hq
    have hQR : q ∈ e.source ∧ (e q).1 ∈ rectangularChartHalf δ s ∧ (e q).2 = 0 :=
      Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hReadRay s)) hq
    constructor
    · intro hCl
      by_contra hs
      have hCont : ContinuousAt (fun z ↦ (e z).1) q := (e.continuousAt hQR.1).fst
      cases s <;> cases t
      · exact hs rfl
      · have hN : (e q).1 ∈ Ioo (-δ) 0 := hQR.2.1
        have hNear : ∀ᶠ z in 𝓝 q, (e z).1 < 0 :=
          hCont.preimage_mem_nhds (Iio_mem_nhds hN.2)
        obtain ⟨z,hz,hneg⟩ := ((mem_closure_iff_frequently.mp hCl).and_eventually hNear).exists
        have hz' : (e z).1 ∈ Ioo 0 δ := ((hReadN true z).mp hz).2.1
        exact (not_lt_of_ge hz'.1.le) hneg
      · have hP : (e q).1 ∈ Ioo 0 δ := hQR.2.1
        have hNear : ∀ᶠ z in 𝓝 q, 0 < (e z).1 :=
          hCont.preimage_mem_nhds (Ioi_mem_nhds hP.1)
        obtain ⟨z,hz,hpos⟩ := ((mem_closure_iff_frequently.mp hCl).and_eventually hNear).exists
        have hz' : (e z).1 ∈ Ioo (-δ) 0 := ((hReadN false z).mp hz).2.1
        exact (not_lt_of_ge hz'.2.le) hpos
      · exact hs rfl
    · intro ht
      subst t
      exact (hInc s true).2 hq
  · intro s
    exact (hInc s true).1

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U)

local notation "I" => Icc (0 : ℝ) 1

/-- At a true earlier-slit contact of a minimizing material cut, the
marked old shore is split into the two distinct local successor banks.
The old and new rays are on the same actual closed slit paths used by
the material prefix. The affine readout retains their original
directions in the material chart. -/
public theorem exists_material_earlier_slit_splice_pairing
    (hU : IsOpen U) (f : ConnectedComponents ↥U)
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    {j k : Fin (F.cuts f).length} (hjk : j < k) {x y : ℂ}
    (hDir : (x,y) = (F.cuts f)[k.val] ∨ (y,x) = (F.cuts f)[k.val])
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2) :
    let C := connectedComponentIn U (F.representative f).val
    let A := C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k.val}, F.path ⟨f,d.val⟩ '' I
    let T := F.path ⟨f,k⟩ '' I
    let S := F.path ⟨f,j⟩ '' I
    let a := (F.chart f).symm x
    ∃ (e : OpenPartialHomeomorph M Plane) (δ : ℝ), 0 < δ ∧ a ∈ e.source ∧ e a = 0 ∧
      e.target = slitTJunctionBox δ ∧
      (∀ v ∈ e.target, (F.chart f) (e.symm v) =
        x + v.1 • (((F.cuts f)[j.val]).2 - ((F.cuts f)[j.val]).1) + v.2 • (y-x)) ∧
      let Old := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
      let New (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ Ioo 0 δ)
      let OldRay (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ {0})
      let NewRay := e.symm '' (({0} : Set ℝ) ×ˢ Ioo 0 δ)
      (∀ z ∈ Old, connectedComponentIn (e.source ∩ A) z = Old) ∧
      (∀ s z, z ∈ New s → connectedComponentIn (e.source ∩ (A \ T)) z = New s) ∧
      (∀ s, New s ⊆ Old ∧ OldRay s ⊆ S ∩ closure Old) ∧
      NewRay ⊆ T ∧
      (∀ s t z, z ∈ OldRay s → (z ∈ closure (New t) ↔ t = s)) ∧
      (∀ s, NewRay ⊆ closure (New s)) := by
  intro C A T S a
  obtain ⟨e,δ,hδ,ha,ht,hTarget,hAffine,hGeom⟩ :=
    F.exists_material_earlier_slit_splice_chart hU f hMin hjk hDir hx
  have hBox : e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ := hTarget
  have hAxis (q : M) (hq : q ∈ e.source) (hzero : (e q).2 = 0) : q ∉ A := by
    have hOld := (hGeom q hq).2.2.2.1.mpr hzero
    exact fun h ↦ h.2 (mem_iUnion.mpr ⟨⟨j,hjk⟩,hOld⟩)
  obtain ⟨hOld,hNew,hSub,hCl,hExclusive,hBoth⟩ :=
    oldSlitSplice_local_shore_pairing e hδ hTarget hAxis (fun q hq ↦ (hGeom q hq).1)
      (fun q hq ↦ (hGeom q hq).2.1) sdiff_subset
  obtain ⟨_,hNewRay,hOldRay,_⟩ := rectangularChart_rays_border_quadrants e hδ hBox
  refine ⟨e,δ,hδ,ha,ht,hTarget,hAffine,hOld,hNew,?_,?_,hExclusive,hBoth⟩
  · intro s
    refine ⟨hSub s,fun q hq ↦ ⟨?_,hCl s hq⟩⟩
    have hq' : q ∈ e.source ∧ (e q).1 ∈ rectangularChartHalf δ s ∧ (e q).2 = 0 :=
      Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hOldRay s)) hq
    exact (hGeom q hq'.1).2.2.2.1.mpr hq'.2.2
  · intro q hq
    have hq' : q ∈ e.source ∧ (e q).1 = 0 ∧ (e q).2 ∈ Ioo 0 δ :=
      Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hNewRay true)) hq
    exact (hGeom q hq'.1).2.2.2.2.mpr ⟨hq'.2.1,hq'.2.2.1.le⟩

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
