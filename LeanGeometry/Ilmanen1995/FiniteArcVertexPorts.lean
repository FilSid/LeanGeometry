module

public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriodsArcs

/-! # The two physical endpoint ports of a finite marked chart-arc decomposition -/

namespace LeanGeometry.Ilmanen1995.LineChartArc

open Filter Function Set Topology
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The false flag selects the left endpoint in the chosen coordinate
and the true flag selects the right endpoint. -/
@[expose] public def endpoint (A : LineChartArc X) (b : Bool) : X :=
  A.chart (if b then A.right else A.left)

/-- The two coordinate endpoints represent different material points. -/
public theorem injective_endpoint (A : LineChartArc X) : Injective A.endpoint := by
  have hL := A.interval_source (left_mem_Icc.mpr A.lt.le)
  have hR := A.interval_source (right_mem_Icc.mpr A.lt.le)
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (A.lt.ne (A.chart.injOn hL hR h)).elim
  · exact (A.lt.ne (A.chart.injOn hR hL h).symm).elim
  · rfl

/-- Each material endpoint is approached by the open arc itself. -/
public theorem endpoint_mem_closure_openArc [T2Space X] (A : LineChartArc X) (b : Bool) :
    A.endpoint b ∈ closure A.openArc := by
  rw [A.closure_openArc]
  cases b
  · exact mem_image_of_mem _ (left_mem_Icc.mpr A.lt.le)
  · exact mem_image_of_mem _ (right_mem_Icc.mpr A.lt.le)

/-- Each point of a closed arc has arbitrarily small material windows
in which its intersection with the open arc is connected. The proof
takes the literal intersection of two open intervals in the arc chart,
including when the base point is an endpoint. -/
public theorem exists_connected_openArc_inter_window [T2Space X]
    (A : LineChartArc X) {x : X} (hx : x ∈ closure A.openArc)
    {W : Set X} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ IsConnected (O ∩ A.openArc) := by
  obtain ⟨t,ht,rfl⟩ := A.closure_openArc ▸ hx
  have hS := A.interval_source ht
  have hn : A.chart.source ∩ A.chart ⁻¹' W ∈ 𝓝 t :=
    inter_mem (A.chart.open_source.mem_nhds hS)
      ((A.chart.continuousAt hS).preimage_mem_nhds (hW.mem_nhds hxW))
  obtain ⟨l,r,hlr,hSmall⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  let O := A.chart '' Ioo l r
  have hSrc : Ioo l r ⊆ A.chart.source := hSmall.trans inter_subset_left
  have hO : IsOpen O := A.chart.isOpen_image_of_subset_source isOpen_Ioo hSrc
  have htO : A.chart t ∈ O := mem_image_of_mem _ hlr
  have hSub : O ⊆ W := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hSmall hu).2
  refine ⟨O,hO,htO,hSub,?_⟩
  have hNe : (O ∩ A.openArc).Nonempty := mem_closure_iff.mp hx O hO htO
  refine ⟨hNe,?_⟩
  change IsPreconnected ((A.chart '' Ioo l r) ∩ (A.chart '' Ioo A.left A.right))
  rw [← A.chart.injOn.image_inter hSrc (Ioo_subset_Icc_self.trans A.interval_source)]
  have hPre : IsPreconnected (Ioo l r ∩ Ioo A.left A.right) := by
    rw [Ioo_inter_Ioo]
    exact isPreconnected_Ioo
  exact hPre.image _ (A.chart.continuousOn.mono (inter_subset_left.trans hSrc))

variable [T2Space X] {V : Set X}
  (A : ConnectedComponents ↥(Vᶜ) → LineChartArc X)
  (hOpen : ∀ e, (A e).openArc = Subtype.val '' (ConnectedComponents.mk ⁻¹' {e}))

include hOpen

omit [T2Space X] in
private theorem openArc_avoids_marks (e : ConnectedComponents ↥(Vᶜ)) : (A e).openArc ⊆ Vᶜ := by
  rw [hOpen e]
  rintro _ ⟨z,_,rfl⟩
  exact z.property

omit [T2Space X] in
private theorem arc_label_eq_of_mem_both {e f : ConnectedComponents ↥(Vᶜ)} {x : X}
    (he : x ∈ (A e).openArc) (hf : x ∈ (A f).openArc) : e = f := by
  obtain ⟨u,hu,huX⟩ := hOpen e ▸ he
  obtain ⟨v,hv,hvX⟩ := hOpen f ▸ hf
  have hUV : u = v := Subtype.ext (huX.trans hvX.symm)
  subst v
  exact (show ConnectedComponents.mk u = e from hu).symm.trans hv

omit [T2Space X] in
private theorem exists_arc_label_containing {C : Set X} (hC : IsConnected C) (hV : C ⊆ Vᶜ) :
    ∃ e : ConnectedComponents ↥(Vᶜ), C ⊆ (A e).openArc := by
  obtain ⟨x,hx⟩ := hC.nonempty
  let x' : ↥(Vᶜ) := ⟨x,hV hx⟩
  refine ⟨ConnectedComponents.mk x',?_⟩
  rw [hOpen, connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image x'.property]
  exact hC.isPreconnected.subset_connectedComponentIn hx hV

/-- At a marked point inside an isolating chart interval, its two
coordinate sides lie in different open arcs. They enumerate exactly
the endpoint ports over that point, and the enumeration follows the
actual left and right coordinate traces. -/
public theorem exists_endpointPorts_equiv_with_chart (B : LineChartArc X) {t : ℝ}
    (ht : t ∈ Ioo B.left B.right) (htV : B.chart t ∈ V)
    (hIsolate : B.closedArc ∩ V ⊆ {B.chart t}) :
    ∃ e : Bool ≃ {d : ConnectedComponents ↥(Vᶜ) × Bool // (A d.1).endpoint d.2 = B.chart t},
      B.chart '' Ioo B.left t ⊆ (A (e false).val.1).openArc ∧
      B.chart '' Ioo t B.right ⊆ (A (e true).val.1).openArc := by
  let x := B.chart t
  let A₀ : LineChartArc X := ⟨B.chart,B.left,t,ht.1,
    (Icc_subset_Icc le_rfl ht.2.le).trans B.interval_source⟩
  let A₁ : LineChartArc X := ⟨B.chart,t,B.right,ht.2,
    (Icc_subset_Icc ht.1.le le_rfl).trans B.interval_source⟩
  let side (b : Bool) := if b then A₁ else A₀
  have hxB : x ∈ B.openArc := mem_image_of_mem _ ht
  have hxS : ∀ b, x ∈ closure (side b).openArc := by
    intro b
    cases b
    · exact A₀.endpoint_mem_closure_openArc true
    · exact A₁.endpoint_mem_closure_openArc false
  have hAvoid : ∀ b, (side b).openArc ⊆ Vᶜ := by
    intro b
    rintro _ ⟨u,hu,rfl⟩ huV
    have hI : u ∈ Icc B.left B.right := by
      cases b
      · exact ⟨(show u ∈ Ioo B.left t from hu).1.le,
          (show u ∈ Ioo B.left t from hu).2.le.trans ht.2.le⟩
      · exact ⟨ht.1.le.trans (show u ∈ Ioo t B.right from hu).1.le,
          (show u ∈ Ioo t B.right from hu).2.le⟩
    have huBV : B.chart u ∈ V := by cases b <;> exact huV
    have he : B.chart u = B.chart t := hIsolate ⟨mem_image_of_mem _ hI,huBV⟩
    have hUT := B.chart.injOn (B.interval_source hI)
      (B.interval_source (Ioo_subset_Icc_self ht)) he
    cases b
    · exact (show u ∈ Ioo B.left t from hu).2.ne hUT
    · exact (show u ∈ Ioo t B.right from hu).1.ne' hUT
  have hSideDisj : Disjoint (side false).openArc (side true).openArc := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,hEq⟩
    have hU : u ∈ Ioo B.left t := hu
    have hV' : v ∈ Ioo t B.right := hv
    have he := B.chart.injOn (B.interval_source
      ⟨ht.1.le.trans hV'.1.le,hV'.2.le⟩)
      (B.interval_source ⟨hU.1.le,hU.2.le.trans ht.2.le⟩) hEq
    exact (hU.2.trans hV'.1).ne he.symm
  have hSplit : B.openArc \ {x} ⊆ (side false).openArc ∪ (side true).openArc := by
    rintro _ ⟨⟨w,hw,rfl⟩,hW⟩
    have hNe : w ≠ t := fun h ↦ hW (h ▸ mem_singleton x)
    rcases lt_or_gt_of_ne hNe with ha | ha
    · exact Or.inl ⟨w,⟨hw.1,ha⟩,rfl⟩
    · exact Or.inr ⟨w,⟨ha,hw.2⟩,rfl⟩
  choose label hLabel using fun b ↦ exists_arc_label_containing A hOpen
    (side b).isConnected_openArc (hAvoid b)
  have hLabelNe : label false ≠ label true := by
    intro he
    let R := A (label false)
    have hxR : x ∈ closure R.openArc := closure_mono (hLabel false) (hxS false)
    obtain ⟨O,hO,hxO,hOB,hConn⟩ :=
      R.exists_connected_openArc_inter_window hxR B.isOpen_openArc hxB
    have hOSplit : O ∩ R.openArc ⊆ (side false).openArc ∪ (side true).openArc := by
      intro z hz
      have hzV : z ∉ V := openArc_avoids_marks A hOpen (label false) hz.2
      exact hSplit ⟨hOB hz.1,fun hzX ↦ hzV ((mem_singleton_iff.mp hzX).symm ▸ htV)⟩
    obtain ⟨u,hu,huS⟩ := mem_closure_iff.mp (hxS false) O hO hxO
    obtain ⟨v,hv,hvS⟩ := mem_closure_iff.mp (hxS true) O hO hxO
    have huO : u ∈ O ∩ R.openArc := ⟨hu,hLabel false huS⟩
    have hvR : v ∈ (A (label false)).openArc := he.symm ▸ hLabel true hvS
    have hvO : v ∈ O ∩ R.openArc := ⟨hv,hvR⟩
    have hLeft := hConn.isPreconnected.subset_left_of_subset_union (side false).isOpen_openArc
      (side true).isOpen_openArc hSideDisj hOSplit ⟨u,huO,huS⟩
    exact disjoint_left.mp hSideDisj (hLeft hvO) hvS
  have hEnd : ∀ b, ∃ flag, (A (label b)).endpoint flag = x := by
    intro b
    have hx := closure_mono (hLabel b) (hxS b)
    rw [(A (label b)).closure_openArc, (A (label b)).closedArc_eq] at hx
    have hEnds := hx.resolve_left (fun h ↦ openArc_avoids_marks A hOpen (label b) h htV)
    rcases mem_insert_iff.mp hEnds with h | h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,(mem_singleton_iff.mp h).symm⟩
  choose flag hFlag using hEnd
  let e (b : Bool) :
      {d : ConnectedComponents ↥(Vᶜ) × Bool // (A d.1).endpoint d.2 = x} :=
    ⟨(label b,flag b),hFlag b⟩
  have hInj : Injective e := by
    intro b c he
    have h := congrArg (fun d ↦ d.val.1) he
    cases b <;> cases c
    · rfl
    · exact (hLabelNe h).elim
    · exact (hLabelNe h.symm).elim
    · rfl
  have hSurj : Surjective e := by
    rintro ⟨⟨j,k⟩,hj⟩
    have hx : x ∈ closure (A j).openArc := hj ▸ (A j).endpoint_mem_closure_openArc k
    obtain ⟨z,hzB,hzA⟩ := mem_closure_iff.mp hx B.openArc B.isOpen_openArc hxB
    have hzV : z ∉ V := openArc_avoids_marks A hOpen j hzA
    have hz : z ∈ (side false).openArc ∪ (side true).openArc :=
      hSplit ⟨hzB,fun hzX ↦ hzV ((mem_singleton_iff.mp hzX).symm ▸ htV)⟩
    have hHit (b : Bool) (h : z ∈ (side b).openArc) :
        e b = ⟨(j,k),hj⟩ := by
      have hL := arc_label_eq_of_mem_both A hOpen (hLabel b h) hzA
      have hK : (A j).endpoint (flag b) = (A j).endpoint k :=
        (hL ▸ hFlag b).trans hj.symm
      exact Subtype.ext (Prod.ext hL ((A j).injective_endpoint hK))
    exact hz.elim (fun h ↦ ⟨false,hHit false h⟩) (fun h ↦ ⟨true,hHit true h⟩)
  exact ⟨Equiv.ofBijective e ⟨hInj,hSurj⟩,hLabel false,hLabel true⟩

/-- Each marked point in the real-charted space has exactly two
labelled endpoint ports in its actual arc decomposition. -/
public theorem exists_endpointPorts_equiv [ChartedSpace ℝ X] (hV : V.Finite)
    (x : X) (hx : x ∈ V) :
    Nonempty (Bool ≃ {d : ConnectedComponents ↥(Vᶜ) × Bool // (A d.1).endpoint d.2 = x}) := by
  let W := (V \ {x})ᶜ
  have hWO : IsOpen W := (hV.sdiff.isClosed).isOpen_compl
  have hxW : x ∈ W := fun h ↦ h.2 (mem_singleton x)
  obtain ⟨B,hxB,hBW⟩ := LineChartArc.exists_at x (hWO.mem_nhds hxW)
  obtain ⟨t,ht,rfl⟩ := hxB
  have hIso : B.closedArc ∩ V ⊆ {B.chart t} := by
    intro z hz
    by_contra h
    exact hBW hz.1 ⟨hz.2,h⟩
  obtain ⟨e,-,-⟩ := exists_endpointPorts_equiv_with_chart A hOpen B ht hx hIso
  exact ⟨e⟩

end LeanGeometry.Ilmanen1995.LineChartArc
