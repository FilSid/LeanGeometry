module

public import LeanGeometry.Ilmanen1995.EmbeddedSheetContact
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Countable contacts between approximating sheets

For Ilmanen (1995), Theorem 2, p. 27, Step 1. The two connected material
patches over the same window can meet at a countable set of values. Deleting
those values preserves connectivity in the window and on both patches.
The resulting excluded quadrant suffices for the volume-limit argument.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped symmDiff

section Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Removing countably many points preserves connectedness of an open ball
in real dimension at least two. -/
public theorem isConnected_ball_sdiff_countable (hd : 1 < Module.finrank ℝ E)
    (x : E) {r : ℝ} (hr : 0 < r) {D : Set E} (hD : D.Countable) :
    IsConnected (Metric.ball x r \ D) := by
  let e := OpenPartialHomeomorph.univBall x r
  have hs : ∀ z, z ∈ e.source := by simp [e]
  have he : Injective e := fun _ _ h ↦ e.injOn (hs _) (hs _) h
  have him : e '' (e ⁻¹' D)ᶜ = Metric.ball x r \ D := by
    rw [← OpenPartialHomeomorph.univBall_target x hr]
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e.map_source (hs _), ha⟩
    · rintro ⟨hz, hn⟩
      exact ⟨e.symm z, fun h ↦ hn (e.right_inv hz ▸ (show e (e.symm z) ∈ D from h)), e.right_inv hz⟩
  rw [← him]
  exact ((hD.preimage he).isConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hd)).image _
    (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

variable [TopologicalSpace M] [ChartedSpace E M]

private theorem exists_connected_deleted_nhd (hd : 1 < Module.finrank ℝ E)
    {D : Set M} (hD : D.Countable) {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ D) := by
  let e := chartAt E x
  have hs : x ∈ e.source := mem_chart_source E x
  have ht := e.map_source hs
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht)
    ((e.symm.continuousAt ht).preimage_mem_nhds (show U ∈ 𝓝 (e.symm (e x)) by
      rwa [e.left_inv hs])))
  let B := Metric.ball (e x) r
  let P := B ∩ e.symm ⁻¹' D
  have hc : P.Countable := MapsTo.countable_of_injOn
    (f := e.symm) (fun _ h ↦ h.2) (e.symm.injOn.mono fun _ h ↦ (hb h.1).1) hD
  have he : e.symm '' (B \ P) = e.symm '' B \ D := by
    ext z
    constructor
    · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun h ↦ hn ⟨ha, h⟩⟩
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨a, ⟨ha, fun h ↦ hn h.2⟩, rfl⟩
  refine ⟨e.symm '' B, ?_, image_subset_iff.mpr (fun _ h ↦ (hb h).2), ?_⟩
  · simpa only [e.left_inv hs] using e.symm.image_mem_nhds ht (Metric.ball_mem_nhds (e x) hr)
  rw [← he]
  exact (isConnected_ball_sdiff_countable hd _ hr hc).image _
    (e.symm.continuousOn.mono fun _ hz ↦ (hb hz.1).1)

/-- An open connected patch in a charted manifold of real dimension at least
two remains connected after deletion of a countable set. -/
public theorem isConnected_open_sdiff_countable (hd : 1 < Module.finrank ℝ E)
    {A D : Set M} (ho : IsOpen A) (ha : IsConnected A) (hD : D.Countable) :
    IsConnected (A \ D) := by
  constructor
  · obtain ⟨x, hx⟩ := ha.nonempty
    obtain ⟨V, _, hv, ⟨z, hz⟩, _⟩ := exists_connected_deleted_nhd hd hD (ho.mem_nhds hx)
    exact ⟨z, hv hz.1, hz.2⟩
  intro U V hu hv hcov hU hV
  by_contra hn
  have hcover : A ⊆ interior (U ∪ D) ∪ interior (V ∪ D) := by
    intro x hx
    obtain ⟨W, hw, hwa, hc⟩ := exists_connected_deleted_nhd hd hD (ho.mem_nhds hx)
    have hsub : W \ D ⊆ U ∪ V := fun _ h ↦ hcov ⟨hwa h.1, h.2⟩
    by_cases h : W \ D ⊆ U
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (mem_of_superset hw fun y hy ↦
        or_iff_not_imp_right.mpr fun hny ↦ h ⟨hy, hny⟩))
    right
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset hw fun y hy ↦ ?_)
    apply or_iff_not_imp_right.mpr
    intro hny
    by_contra hvy
    obtain ⟨z, hz, hzu, hzv⟩ := hc.2 U V hu hv hsub
      ⟨y, ⟨hy, hny⟩, (hsub ⟨hy, hny⟩).resolve_right hvy⟩
      (by
        by_contra hh
        exact h fun z hz ↦ (hsub hz).resolve_right fun hzv ↦ hh ⟨z, hz, hzv⟩)
    exact hn ⟨z, ⟨hwa hz.1, hz.2⟩, hzu, hzv⟩
  obtain ⟨x, hx, hxU⟩ := hU
  obtain ⟨y, hy, hyV⟩ := hV
  obtain ⟨z, hz, hzU, hzV⟩ := ha.2 _ _ isOpen_interior isOpen_interior hcover
    ⟨x, hx.1, interior_maximal subset_union_left hu hxU⟩
    ⟨y, hy.1, interior_maximal subset_union_left hv hyV⟩
  obtain ⟨W, _, hw, ⟨w, hw', hnd⟩, _⟩ := exists_connected_deleted_nhd hd hD
    (inter_mem (ho.mem_nhds hz) (inter_mem (mem_interior_iff_mem_nhds.mp hzU)
      (mem_interior_iff_mem_nhds.mp hzV)))
  exact hn ⟨w, ⟨(hw hw').1, hnd⟩, (hw hw').2.1.resolve_right hnd, (hw hw').2.2.resolve_right hnd⟩

end Manifold

section Sheets

variable {M H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem connected_punctured_image (hd : 1 < Module.finrank ℝ H) {A : Set M}
    {D : Set E} (hD : D.Countable) (ho : IsOpen A) (ha : IsConnected A)
    {f : M → E} (hc : ContinuousOn f A) (hi : InjOn f A) :
    IsConnected (f '' A \ D) := by
  let R := A ∩ f ⁻¹' D
  have hR : R.Countable := MapsTo.countable_of_injOn
    (f := f) (fun _ h ↦ h.2) (hi.mono inter_subset_left) hD
  have him : f '' (A \ R) = f '' A \ D := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h ↦ hn ⟨hx, h⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun h ↦ hn h.2⟩, rfl⟩
  rw [← him]
  exact (isConnected_open_sdiff_countable hd ho ha hR).image f (hc.mono sdiff_subset)

/-- Two connected patches over the same open ball, individually injective,
with at most countably many common values. At least one quadrant of their
phases lies entirely in the contact set. No regularity of the contact set
or disjointness on the sphere is required. -/
public theorem exists_sheetSide_inter_subset_contact
    (hd : 1 < Module.finrank ℝ H) (he : 1 < Module.finrank ℝ E)
    {x : E} {r : ℝ} (hr : 0 < r) {A B : Set M} {P Q : Set E} {f g : M → E}
    (ho : IsOpen A) (ha : IsConnected A) (hc : ContinuousOn f A) (hi : InjOn f A)
    (ho' : IsOpen B) (hb : IsConnected B) (hc' : ContinuousOn g B) (hi' : InjOn g B)
    (hP : Metric.ball x r ∩ frontier P = f '' A)
    (hQ : Metric.ball x r ∩ frontier Q = g '' B)
    (hct : (f '' A ∩ g '' B).Countable) :
    ∃ i j, Metric.ball x r ∩ (sheetSide P i ∩ sheetSide Q j) ⊆ f '' A ∩ g '' B := by
  let D := f '' A ∩ g '' B
  let U := Metric.ball x r \ D
  have hU : IsConnected U := isConnected_ball_sdiff_countable he x hr hct
  have hP' : U ∩ frontier P = f '' A \ D := by
    rw [← hP]
    ext
    exact and_assoc.trans (and_congr_right fun _ ↦ and_comm) |>.trans and_assoc.symm
  have hQ' : U ∩ frontier Q = g '' B \ D := by
    rw [← hQ]
    ext
    exact and_assoc.trans (and_congr_right fun _ ↦ and_comm) |>.trans and_assoc.symm
  have hA : IsConnected (U ∩ frontier P) := hP'.symm ▸ connected_punctured_image hd hct ho ha hc hi
  have hB : IsConnected (U ∩ frontier Q) := hQ'.symm ▸ connected_punctured_image hd hct ho' hb hc' hi'
  have hdj : Disjoint (U ∩ frontier P) (U ∩ frontier Q) := by
    rw [hP', hQ']
    exact disjoint_left.mpr fun _ ha hb ↦ ha.2 ⟨ha.1, hb.1⟩
  obtain ⟨i, j, hij⟩ := exists_empty_sheetSide_inter_of_disjoint_frontiers
    hU.2 hA hB.2 hdj
  exact ⟨i, j, fun z hz ↦ by_contra fun hn ↦ eq_empty_iff_forall_notMem.mp hij z
    ⟨⟨hz.1, hn⟩, hz.2⟩⟩

end Sheets

section Limit

variable {E ι : Type*} [MeasurableSpace E] {l : Filter ι}

/-- The phases need only exclude a quadrant modulo a null set frequently.
The quadrant and the exceptional set can vary, and the approximation may
take place on larger, varying windows. -/
public theorem exists_null_sheetSide_inter_of_frequently_null
    (μ : Measure E) {U A B : Set E} {P Q : ι → Set E}
    (hsep : ∃ᶠ k in l, ∃ i j, μ (U ∩ (sheetSide (P k) i ∩ sheetSide (Q k) j)) = 0)
    (hP : Tendsto (fun k ↦ μ (U ∩ (A ∆ P k))) l (𝓝 0))
    (hQ : Tendsto (fun k ↦ μ (U ∩ (B ∆ Q k))) l (𝓝 0)) :
    ∃ i j, μ (U ∩ (sheetSide A i ∩ sheetSide B j)) = 0 := by
  have hSum := hP.add hQ
  rw [zero_add] at hSum
  by_contra! hpos
  have hsmall : ∀ᶠ k in l, ∀ i j,
      μ (U ∩ (A ∆ P k)) + μ (U ∩ (B ∆ Q k)) < μ (U ∩ (sheetSide A i ∩ sheetSide B j)) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      hSum.eventually_lt tendsto_const_nhds (pos_iff_ne_zero.mpr (hpos i j))
  obtain ⟨k, ⟨i, j, hnull⟩, hs⟩ := (hsep.and_eventually hsmall).exists
  have herr {S T : Set E} {b : Bool} {z : E} (hz : z ∈ sheetSide S b)
      (hn : z ∉ sheetSide T b) : z ∈ S ∆ T := by
    cases b
    · exact .inr ⟨not_not.mp hn, hz⟩
    · exact .inl ⟨hz, hn⟩
  have hsub : U ∩ (sheetSide A i ∩ sheetSide B j) ⊆
      (U ∩ (A ∆ P k) ∪ U ∩ (B ∆ Q k)) ∪ U ∩ (sheetSide (P k) i ∩ sheetSide (Q k) j) := by
    rintro z ⟨hz, hi, hj⟩
    by_cases hp : z ∈ sheetSide (P k) i
    · by_cases hq : z ∈ sheetSide (Q k) j
      · exact .inr ⟨hz, hp, hq⟩
      exact .inl (.inr ⟨hz, herr hj hq⟩)
    exact .inl (.inl ⟨hz, herr hi hp⟩)
  have hle := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  rw [hnull, add_zero] at hle
  exact (hs i j).not_ge (hle.trans (measure_union_le _ _))

end Limit

/-- Limiting phases of two sheets on the same sequence of cuts have a null
quadrant if the sheets meet at countably many points on arbitrarily late
cuts. The common observation window need only fit inside those cuts.
The maps may be different and are required to be injective only on their
own patches. -/
public theorem exists_null_sheetSide_inter_of_countable_contacts
    {M H E ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (hd : 1 < Module.finrank ℝ H) (he : 1 < Module.finrank ℝ E)
    (μ : Measure E) [NullSingletonClass μ] {l : Filter ι}
    {U L N : Set E} {P Q : ι → Set E} {A B : ι → Set M} {f g : ι → M → E}
    {x : ι → E} {r : ι → ℝ}
    (hcuts : ∃ᶠ k in l,
      0 < r k ∧ U ⊆ Metric.ball (x k) (r k) ∧
      IsOpen (A k) ∧ IsConnected (A k) ∧ ContinuousOn (f k) (A k) ∧ InjOn (f k) (A k) ∧
      IsOpen (B k) ∧ IsConnected (B k) ∧ ContinuousOn (g k) (B k) ∧ InjOn (g k) (B k) ∧
      Metric.ball (x k) (r k) ∩ frontier (P k) = f k '' A k ∧
      Metric.ball (x k) (r k) ∩ frontier (Q k) = g k '' B k ∧
      (f k '' A k ∩ g k '' B k).Countable)
    (hP : Tendsto (fun k ↦ μ (U ∩ (L ∆ P k))) l (𝓝 0))
    (hQ : Tendsto (fun k ↦ μ (U ∩ (N ∆ Q k))) l (𝓝 0)) :
    ∃ i j, μ (U ∩ (sheetSide L i ∩ sheetSide N j)) = 0 := by
  refine exists_null_sheetSide_inter_of_frequently_null μ ?_ hP hQ
  apply hcuts.mono
  rintro k ⟨hr, hU, ho, ha, hc, hi, ho', hb, hc', hi', hp, hq, hct⟩
  obtain ⟨i, j, hij⟩ :=
    exists_sheetSide_inter_subset_contact hd he hr ho ha hc hi ho' hb hc' hi' hp hq hct
  exact ⟨i, j, (hct.mono ((inter_subset_inter_left _ hU).trans hij)).measure_zero μ⟩

end LeanGeometry.Ilmanen1995
