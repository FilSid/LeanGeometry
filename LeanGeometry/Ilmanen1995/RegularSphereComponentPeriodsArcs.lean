module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.Set.Finite.Lemmas

/-! # Finite arcs in a compact space locally modeled on the real line

A finite cover by closed coordinate arcs supplies a set of marked endpoints. Cutting each
coordinate arc at every physical mark gives the actual connected components off those
marks. The construction needs no orientability or differentiability of the atlas.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Filter Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- A nondegenerate closed interval inside a genuine local coordinate inverse. -/
structure LineChartArc (X : Type*) [TopologicalSpace X] where
  chart : OpenPartialHomeomorph ℝ X
  left : ℝ
  right : ℝ
  lt : left < right
  interval_source : Icc left right ⊆ chart.source

namespace LineChartArc

def openArc (A : LineChartArc X) : Set X :=
  A.chart '' Ioo A.left A.right

def closedArc (A : LineChartArc X) : Set X :=
  A.chart '' Icc A.left A.right

def ends (A : LineChartArc X) : Set X :=
  {A.chart A.left, A.chart A.right}

theorem isOpen_openArc (A : LineChartArc X) : IsOpen A.openArc :=
  A.chart.isOpen_image_of_subset_source isOpen_Ioo (Ioo_subset_Icc_self.trans A.interval_source)

theorem isConnected_openArc (A : LineChartArc X) : IsConnected A.openArc :=
  (isConnected_Ioo A.lt).image _ (A.chart.continuousOn.mono
    (Ioo_subset_Icc_self.trans A.interval_source))

theorem isCompact_closedArc (A : LineChartArc X) : IsCompact A.closedArc :=
  isCompact_Icc.image_of_continuousOn (A.chart.continuousOn.mono A.interval_source)

theorem closedArc_eq (A : LineChartArc X) : A.closedArc = A.openArc ∪ A.ends := by
  ext x
  change x ∈ A.chart '' Icc A.left A.right ↔ _
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · right
      simp [ends, ← h]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · right
      simp [ends, h']
    exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | hx)
    · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rcases (mem_insert_iff.mp hx) with rfl | hx
    · exact ⟨_, left_mem_Icc.mpr A.lt.le, rfl⟩
    rw [mem_singleton_iff] at hx
    exact ⟨_, right_mem_Icc.mpr A.lt.le, hx.symm⟩

theorem closure_openArc [T2Space X] (A : LineChartArc X) :
    closure A.openArc = A.closedArc := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) A.isCompact_closedArc.isClosed
  · have hClosure : closure (Ioo A.left A.right) = Icc A.left A.right := closure_Ioo A.lt.ne
    have hCont : ContinuousOn A.chart (closure (Ioo A.left A.right)) := by
      rw [hClosure]
      exact A.chart.continuousOn.mono A.interval_source
    rw [closedArc, ← hClosure]
    exact hCont.image_closure

theorem openArc_eq_connectedComponentIn [T2Space X] (A : LineChartArc X)
    {V : Set X} (hV : A.ends ⊆ V) (hAvoid : A.openArc ⊆ Vᶜ)
    {x : X} (hx : x ∈ A.openArc) :
    A.openArc = connectedComponentIn Vᶜ x := by
  have hs : IsClopen ((↑) ⁻¹' A.openArc : Set ↥(Vᶜ)) := by
    refine ⟨?_, A.isOpen_openArc.preimage continuous_subtype_val⟩
    have hEq : ((↑) ⁻¹' A.openArc : Set ↥(Vᶜ)) = (↑) ⁻¹' A.closedArc := by
      ext z
      simp only [mem_preimage, closedArc_eq, mem_union]
      exact ⟨Or.inl, fun h ↦ h.resolve_right (fun hEnd ↦ z.property (hV hEnd))⟩
    rw [hEq]
    exact A.isCompact_closedArc.isClosed.preimage continuous_subtype_val
  refine Subset.antisymm (A.isConnected_openArc.isPreconnected.subset_connectedComponentIn hx
    hAvoid) ?_
  rw [connectedComponentIn_eq_image (hAvoid hx)]
  rintro _ ⟨z, hz, rfl⟩
  exact hs.connectedComponent_subset (x := ⟨x, hAvoid hx⟩) hx hz

/-- The segment around an unmarked position between the closest marks to its left and right. -/
theorem exists_split [T2Space X] (A : LineChartArc X)
    {V : Set X} (hFinite : V.Finite) (hV : A.ends ⊆ V)
    {x : X} (hx : x ∈ A.openArc) (hxNot : x ∉ V) :
    ∃ a b, ∃ hab : a < b, ∃ hsub : Icc a b ⊆ A.chart.source,
      let B : LineChartArc X := ⟨A.chart, a, b, hab, hsub⟩
      Icc a b ⊆ Icc A.left A.right ∧ B.ends ⊆ V ∧ x ∈ B.openArc ∧
        B.openArc = connectedComponentIn Vᶜ x := by
  classical
  obtain ⟨t, ht, rfl⟩ := hx
  let marks := Icc A.left A.right ∩ A.chart ⁻¹' V
  have hm : marks.Finite := hFinite.of_injOn (f := A.chart) (fun _ h ↦ h.2)
    (A.chart.injOn.mono (inter_subset_left.trans A.interval_source))
  have hL : A.left ∈ marks := ⟨left_mem_Icc.mpr A.lt.le, hV (by simp [ends])⟩
  have hR : A.right ∈ marks := ⟨right_mem_Icc.mpr A.lt.le, hV (by simp [ends])⟩
  obtain ⟨a, ha, hamax⟩ := Set.exists_max_image (marks ∩ Iic t) id (hm.inter_of_left _)
    ⟨A.left, hL, ht.1.le⟩
  obtain ⟨b, hb, hbmin⟩ := Set.exists_min_image (marks ∩ Ici t) id (hm.inter_of_left _)
    ⟨A.right, hR, ht.2.le⟩
  have hat : a < t := lt_of_le_of_ne ha.2 (fun h ↦ hxNot (h ▸ ha.1.2))
  have htb : t < b := lt_of_le_of_ne hb.2 (fun h ↦ hxNot (h.symm ▸ hb.1.2))
  have hsub : Icc a b ⊆ Icc A.left A.right := Icc_subset_Icc ha.1.1.1 hb.1.1.2
  let B : LineChartArc X := ⟨A.chart, a, b, hat.trans htb, hsub.trans A.interval_source⟩
  have hEnds : B.ends ⊆ V := by
    intro z hz
    simp only [ends, B, mem_insert_iff, mem_singleton_iff] at hz
    exact hz.elim (fun h ↦ h ▸ ha.1.2) (fun h ↦ h ▸ hb.1.2)
  have hAvoid : B.openArc ⊆ Vᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hsV
    have hsMark : s ∈ marks := ⟨hsub (Ioo_subset_Icc_self hs), hsV⟩
    by_cases hst : s ≤ t
    · exact (not_le_of_gt hs.1) (hamax s ⟨hsMark, hst⟩)
    · exact (not_le_of_gt hs.2) (hbmin s ⟨hsMark, le_of_not_ge hst⟩)
  have hMem : A.chart t ∈ B.openArc := ⟨t, ⟨hat, htb⟩, rfl⟩
  exact ⟨a, b, B.lt, B.interval_source, hsub, hEnds, hMem,
    B.openArc_eq_connectedComponentIn hEnds hAvoid hMem⟩


/-- Choose a real chart arc whose interior contains the center inside a prescribed neighborhood. -/
theorem exists_at [ChartedSpace ℝ X] (x : X) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ A : LineChartArc X, x ∈ A.openArc ∧ A.closedArc ⊆ W := by
  let e := chartAt ℝ x
  have hx : x ∈ e.source := mem_chart_source ℝ x
  have hN : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds
        (by rwa [e.left_inv hx]))
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨a', haa', ha'x⟩ := exists_between hab.1
  obtain ⟨b', hxb', hb'b⟩ := exists_between hab.2
  have hI : Icc a' b' ⊆ e.target ∩ e.symm ⁻¹' W :=
    fun _ hz ↦ hsub ⟨haa'.trans_le hz.1, hz.2.trans_lt hb'b⟩
  exact ⟨⟨e.symm, a', b', ha'x.trans hxb', fun t ht ↦ (hI ht).1⟩,
    ⟨e x, ⟨ha'x, hxb'⟩, e.left_inv hx⟩, fun x' hx' ↦ by
      obtain ⟨t, ht, rfl⟩ := hx'
      exact (hI ht).2⟩

/-- In a compact real-charted Hausdorff space, finitely many actual physical endpoints
cut the space into finitely many distinct chart intervals. The edge labels are the
connected components of the actual open complement of the marked set. -/
theorem exists_finite_chartArc_decomposition [T2Space X] [ChartedSpace ℝ X]
    [CompactSpace X] :
    ∃ (V : Set X) (_ : V.Finite) (_ : Finite (ConnectedComponents ↥(Vᶜ)))
      (A : ConnectedComponents ↥(Vᶜ) → LineChartArc X),
      (∀ e, (A e).ends ⊆ V) ∧
      (∀ e, (A e).openArc = Subtype.val '' (ConnectedComponents.mk ⁻¹' {e})) := by
  classical
  choose B hB _ using (fun x : X ↦ exists_at x (W := univ) univ_mem)
  have hCov : (univ : Set X) ⊆ ⋃ x, (B x).openArc :=
    fun x _ ↦ mem_iUnion_of_mem x (hB x)
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (B x).openArc)
    (fun x ↦ (B x).isOpen_openArc) hCov
  let V := ⋃ i : I, (B i).ends
  have hV : V.Finite := finite_iUnion (fun i : I ↦ (finite_singleton _).insert _)
  choose p hp using (ConnectedComponents.surjective_coe (α := ↥(Vᶜ)))
  have hIn (e : ConnectedComponents ↥(Vᶜ)) :
      ∃ i : I, (p e).val ∈ (B i).openArc := by
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hI (mem_univ (p e).val))
    exact ⟨⟨i, hi⟩, hpi⟩
  choose c hc using hIn
  have hEnd (e : ConnectedComponents ↥(Vᶜ)) : (B (c e)).ends ⊆ V :=
    subset_iUnion (fun i : I ↦ (B i).ends) (c e)
  choose a b hab hs hSub hEnds hMem hArc using
    (fun e ↦ (B (c e)).exists_split hV (hEnd e) (hc e) (p e).property)
  let A (e : ConnectedComponents ↥(Vᶜ)) : LineChartArc X :=
    ⟨(B (c e)).chart, a e, b e, hab e, hs e⟩
  have hOpen (e : ConnectedComponents ↥(Vᶜ)) :
      (A e).openArc = Subtype.val '' (ConnectedComponents.mk ⁻¹' {e}) := by
    rw [hArc e, connectedComponentIn_eq_image (p e).property]
    congr 1
    ext z
    change z ∈ connectedComponent (p e) ↔ ConnectedComponents.mk z = e
    nth_rw 2 [← hp e]
    exact (ConnectedComponents.coe_eq_coe' (x := z) (y := p e)).symm
  have hAinj : Injective (fun e ↦ (A e).openArc) := by
    intro e f hef
    have hp' : (p e).val ∈ (A f).openArc := by
      rw [← show (A e).openArc = (A f).openArc from hef]
      exact hMem e
    rw [hOpen] at hp'
    obtain ⟨z, hz, heq⟩ := hp'
    have hSame : z = p e := Subtype.ext heq
    subst z
    simpa only [mem_preimage, mem_singleton_iff, hp] using hz
  let marks (i : I) := Icc (B i).left (B i).right ∩ (B i).chart ⁻¹' V
  have hMarks (i : I) : (marks i).Finite :=
    hV.of_injOn (f := (B i).chart) (fun _ h ↦ h.2)
      ((B i).chart.injOn.mono (inter_subset_left.trans (B i).interval_source))
  let (i : I) : Finite (marks i) := hMarks i
  let code (e : ConnectedComponents ↥(Vᶜ)) : Σ i : I, marks i × marks i :=
    ⟨c e, ⟨a e, hSub e (left_mem_Icc.mpr (hab e).le), hEnds e (by simp [ends])⟩,
      ⟨b e, hSub e (right_mem_Icc.mpr (hab e).le), hEnds e (by simp [ends])⟩⟩
  have hCode : Injective code := by
    intro e f he
    have hChart : c e = c f := congrArg Sigma.fst he
    have hLeft : a e = a f := congrArg (fun s ↦ s.2.1.val) he
    have hRight : b e = b f := congrArg (fun s ↦ s.2.2.val) he
    apply hAinj
    change (B (c e)).chart '' Ioo (a e) (b e) = (B (c f)).chart '' Ioo (a f) (b f)
    rw [hChart, hLeft, hRight]
  exact ⟨V, hV, Finite.of_injective code hCode, A, hEnds, hOpen⟩

end LineChartArc

end LeanGeometry.Ilmanen1995
