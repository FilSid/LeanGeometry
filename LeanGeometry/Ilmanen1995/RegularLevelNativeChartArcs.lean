module

public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriodsArcs

/-! # Actual coordinate charts of the finite regular-level pieces -/

namespace LeanGeometry.Ilmanen1995.LineChartArc

open Set Filter Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Choose a real chart arc whose interior contains the center inside a prescribed neighborhood. -/
public theorem exists_at_native_chart [ChartedSpace ℝ X] (x : X) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ A : LineChartArc X, x ∈ A.openArc ∧ A.closedArc ⊆ W ∧ A.chart = (chartAt ℝ x).symm := by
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
      exact (hI ht).2, rfl⟩

/-- In a compact real-charted Hausdorff space, finitely many actual physical endpoints
cut the space into finitely many distinct chart intervals. The edge labels are the
connected components of the actual open complement of the marked set. -/
public theorem exists_finite_native_chartArc_decomposition [T2Space X] [ChartedSpace ℝ X]
    [CompactSpace X] :
    ∃ (V : Set X) (_ : V.Finite) (_ : Finite (ConnectedComponents ↥(Vᶜ)))
      (A : ConnectedComponents ↥(Vᶜ) → LineChartArc X),
      (∀ e, (A e).ends ⊆ V) ∧
      (∀ e, (A e).openArc = Subtype.val '' (ConnectedComponents.mk ⁻¹' {e})) ∧
      (∀ e, ∃ x : X, (A e).chart = (chartAt ℝ x).symm) := by
  classical
  choose B hB _ hNative using (fun x : X ↦ exists_at_native_chart x (W := univ) univ_mem)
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
  exact ⟨V, hV, Finite.of_injective code hCode, A, hEnds, hOpen,fun e ↦ ⟨c e,hNative (c e)⟩⟩

end LeanGeometry.Ilmanen1995.LineChartArc
