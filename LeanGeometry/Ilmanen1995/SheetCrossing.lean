module

public import LeanGeometry.Ilmanen1995.EmbeddedSheetContact
import all LeanGeometry.Ilmanen1995.EmbeddedSheetContact
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Detecting an actual side change at an intersection of sheets

At a crossing of phases in a ball, one of the two connected separating
sheets has points strictly on both sides of the other arbitrarily near
a contact, unless an open part of one sheet is shared. This argument
also permits a countable exceptional set on each sheet whenever removing
it leaves the sheet connected and dense.
-/

namespace LeanGeometry.Ilmanen1995

open Set Topology Filter

variable {E : Type*} [TopologicalSpace E] {B S T P Q : Set E}

/-- Points of a sheet approached along that sheet from both open sides of
a phase. Higher order tangential crossings are included. -/
@[expose] public def sheetCrossings (S P : Set E) : Set E :=
  S ∩ (closure (S ∩ interior P) ∩ closure (S ∩ interior Pᶜ))

/-- A two-sided neighborhood description at each point of the sheet.
Every nearby sheet point belongs to both closures. -/
@[expose] public def HasLocalSheetSides (B S : Set E) : Prop :=
  ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∃ U V : Set E, IsPreconnected U ∧ IsPreconnected V ∧
    U ⊆ W ∩ (B \ S) ∧ V ⊆ W ∩ (B \ S) ∧ W ∩ (B \ S) ⊆ U ∪ V ∧
    W ∩ S ⊆ closure U ∩ closure V

/-- Deleting a relatively nowhere dense part of a single two-sided sheet
cannot disconnect the ambient window. -/
public theorem isPreconnected_sdiff_of_local_sheet_sides
    (hB : IsPreconnected B) (hS : S ⊆ B) (hsides : HasLocalSheetSides B S)
    {D : Set E} (hD : D ⊆ S) (hd : S ⊆ closure (S \ D)) :
    IsPreconnected (B \ D) := by
  let X := B \ D
  have hdense : B ⊆ closure X := by
    intro x hx
    by_cases h : x ∈ D
    · exact closure_mono (sdiff_subset_sdiff_left hS) (hd (hD h))
    exact subset_closure ⟨hx, h⟩
  apply isPreconnected_closed_iff.mpr
  intro F G hf hg hcov hF hG
  have hcover : B ⊆ closure (X ∩ F) ∪ closure (X ∩ G) := by
    rw [← closure_union]
    exact hdense.trans (closure_mono fun x hx ↦
      (hcov hx).elim (fun h ↦ .inl ⟨hx, h⟩) fun h ↦ .inr ⟨hx, h⟩)
  obtain ⟨a, ha, haf⟩ := hF
  obtain ⟨b, hb, hbg⟩ := hG
  obtain ⟨x, hx, hxf, hxg⟩ := isPreconnected_closed_iff.mp hB _ _
    isClosed_closure isClosed_closure hcover
    ⟨a, ha.1, subset_closure ⟨ha, haf⟩⟩ ⟨b, hb.1, subset_closure ⟨hb, hbg⟩⟩
  by_cases hxD : x ∈ D
  · obtain ⟨W, hw, U, V, hu, hv, huW, hvW, hwuv, hboth⟩ := hsides x (hD hxD)
    obtain ⟨z, hzw, hz⟩ := mem_closure_iff_nhds.mp (hd (hD hxD)) W hw
    obtain ⟨hzu, hzv⟩ := hboth ⟨hzw, hz.1⟩
    have hlocal : IsPreconnected (W ∩ X) := by
      have h1 : IsPreconnected (insert z U) :=
        hu.subset_closure (subset_insert _ _) (insert_subset hzu subset_closure)
      have h2 : IsPreconnected (insert z V) :=
        hv.subset_closure (subset_insert _ _) (insert_subset hzv subset_closure)
      have hzX : z ∈ W ∩ X := ⟨hzw, hS hz.1, hz.2⟩
      have hsub : W ∩ (B \ S) ⊆ W ∩ X := fun _ h ↦ ⟨h.1, h.2.1, fun hd' ↦ h.2.2 (hD hd')⟩
      refine (h1.union z (mem_insert _ _) (mem_insert _ _) h2).subset_closure
        (union_subset (insert_subset hzX (huW.trans hsub)) (insert_subset hzX (hvW.trans hsub))) ?_
      intro y hy
      by_cases hys : y ∈ S
      · exact closure_mono ((subset_insert _ _).trans subset_union_left) (hboth ⟨hy.1, hys⟩).1
      exact subset_closure ((hwuv ⟨hy.1, hy.2.1, hys⟩).imp (fun h ↦ subset_insert _ _ h) (fun h ↦ subset_insert _ _ h))
    obtain ⟨a, haw, ha, haf⟩ := mem_closure_iff_nhds.mp hxf W hw
    obtain ⟨b, hbw, hb, hbg⟩ := mem_closure_iff_nhds.mp hxg W hw
    obtain ⟨y, hy, hyf, hyg⟩ := isPreconnected_closed_iff.mp hlocal F G hf hg
      (fun _ h ↦ hcov h.2) ⟨a, ⟨haw, ha⟩, haf⟩ ⟨b, ⟨hbw, hb⟩, hbg⟩
    exact ⟨y, hy.2, hyf, hyg⟩
  exact ⟨x, ⟨hx, hxD⟩, closure_minimal inter_subset_right hf hxf,
    closure_minimal inter_subset_right hg hxg⟩

private theorem one_side_of_no_crossing {A : Set E}
    (hs : IsPreconnected A) (ha : A ⊆ S) (had : S ⊆ closure A)
    (hcross : Disjoint A (sheetCrossings S P))
    (hd : S ⊆ closure (S \ frontier P)) :
    ∃ b, S \ frontier P ⊆ interior (sheetSide P b) := by
  let U := S ∩ interior P
  let V := S ∩ interior Pᶜ
  have hcov : S ⊆ closure U ∪ closure V := by
    rw [← closure_union]
    refine hd.trans (closure_mono ?_)
    rintro z ⟨hz, hn⟩
    have hmem : z ∈ interior P ∪ interior Pᶜ := by
      rwa [← compl_frontier_eq_union_interior]
    exact hmem.elim (fun h ↦ .inl ⟨hz, h⟩) fun h ↦ .inr ⟨hz, h⟩
  have hone : A ⊆ closure U ∨ A ⊆ closure V := by
    by_cases hu : A ⊆ closure U
    · exact .inl hu
    by_cases hv : A ⊆ closure V
    · exact .inr hv
    obtain ⟨u, hu, hnu⟩ := not_subset.mp hu
    obtain ⟨v, hv, hnv⟩ := not_subset.mp hv
    obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.mp hs _ _
      isClosed_closure isClosed_closure (ha.trans hcov)
      ⟨v, hv, (hcov (ha hv)).resolve_right hnv⟩ ⟨u, hu, (hcov (ha hu)).resolve_left hnu⟩
    exact (disjoint_left.mp hcross hz ⟨ha hz, hzu, hzv⟩).elim
  have hside (b : Bool) (h : A ⊆ closure (S ∩ interior (sheetSide P b))) :
      S \ frontier P ⊆ interior (sheetSide P b) := by
    rintro z ⟨hz, hn⟩
    have hz' : z ∈ closure (sheetSide P b) :=
      closure_mono (inter_subset_right.trans interior_subset)
        (closure_minimal h isClosed_closure (had hz))
    by_contra hbad
    apply hn
    have hfr : z ∈ frontier (sheetSide P b) := ⟨hz', hbad⟩
    cases b
    · exact frontier_compl P ▸ (show z ∈ frontier Pᶜ from hfr)
    · exact hfr
  exact hone.elim (fun h ↦ ⟨true, hside true h⟩) (fun h ↦ ⟨false, hside false h⟩)


/-- A local criterion for exclusion of one quadrant. A connected dense
part of each sheet avoids all points of genuine side change. No relatively
open part of either sheet is shared. Contacts remaining on the closed
sides may be uncountable. -/
public theorem exists_sheetSide_inter_subset_of_no_crossing
    (hB : IsPreconnected B) (hP : B ∩ frontier P = S) (hQ : B ∩ frontier Q = T)
    (hsides : HasLocalSheetSides B S)
    {A C : Set E} (ha : IsConnected A) (hc : IsPreconnected C)
    (haS : A ⊆ S) (hcT : C ⊆ T) (has : S ⊆ closure A) (hct : T ⊆ closure C)
    (hSa : Disjoint A (sheetCrossings S Q)) (hTc : Disjoint C (sheetCrossings T P))
    (hs : S ⊆ closure (S \ T)) (ht : T ⊆ closure (T \ S)) :
    ∃ i j, B ∩ (sheetSide P i ∩ sheetSide Q j) ⊆ S ∩ T := by
  have hSB : S ⊆ B := hP ▸ inter_subset_left
  have hTB : T ⊆ B := hQ ▸ inter_subset_left
  have hS' : S \ T = S \ frontier Q := by
    rw [← hQ]
    exact Subset.antisymm (fun _ h ↦ ⟨h.1, fun hn ↦ h.2 ⟨hSB h.1, hn⟩⟩)
      (fun _ h ↦ ⟨h.1, fun hn ↦ h.2 hn.2⟩)
  have hT' : T \ S = T \ frontier P := by
    rw [← hP]
    exact Subset.antisymm (fun _ h ↦ ⟨h.1, fun hn ↦ h.2 ⟨hTB h.1, hn⟩⟩)
      (fun _ h ↦ ⟨h.1, fun hn ↦ h.2 hn.2⟩)
  obtain ⟨i, hi⟩ := one_side_of_no_crossing hc hcT hct hTc (hT' ▸ ht)
  obtain ⟨j, hj⟩ := one_side_of_no_crossing ha.2 haS has hSa (hS' ▸ hs)
  let X := B \ (S ∩ T)
  have hX : IsPreconnected X := isPreconnected_sdiff_of_local_sheet_sides hB hSB hsides
    inter_subset_left (hs.trans (closure_mono (sdiff_subset_sdiff_right inter_subset_right)))
  have hXQ : X ∩ frontier Q ⊆ interior (sheetSide P i) := by
    rintro x ⟨hx, hxQ⟩
    have hxt : x ∈ T := hQ ▸ (show x ∈ B ∩ frontier Q from ⟨hx.1, hxQ⟩)
    apply hi
    rw [← hT']
    exact ⟨hxt, fun hxs ↦ hx.2 ⟨hxs, hxt⟩⟩
  have hXP : X ∩ frontier P ⊆ interior (sheetSide Q j) := by
    rintro x ⟨hx, hxP⟩
    have hxs : x ∈ S := hP ▸ (show x ∈ B ∩ frontier P from ⟨hx.1, hxP⟩)
    apply hj
    rw [← hS']
    exact ⟨hxs, fun hxt ↦ hx.2 ⟨hxs, hxt⟩⟩
  let U := interior (sheetSide P i) ∪ interior (sheetSide Q j)
  let V := interior (sheetSide P i)ᶜ ∩ interior (sheetSide Q j)ᶜ
  have hcov : X ⊆ U ∪ V := by
    intro x hx
    by_cases h : x ∈ U
    · exact .inl h
    have hnp : x ∉ frontier P := fun h' ↦ h (.inr (hXP ⟨hx, h'⟩))
    have hnq : x ∉ frontier Q := fun h' ↦ h (.inl (hXQ ⟨hx, h'⟩))
    exact .inr ⟨mem_other_interior i hnp (fun hp ↦ h (.inl hp)),
      mem_other_interior j hnq (fun hq ↦ h (.inr hq))⟩
  have hd : Disjoint U V := by
    refine disjoint_left.mpr ?_
    rintro x (h | h) hx
    · exact (interior_subset hx.1) (interior_subset h)
    · exact (interior_subset hx.2) (interior_subset h)
  obtain ⟨a, ha'⟩ := ha.nonempty
  obtain ⟨y, _, hy, hyn⟩ := mem_closure_iff_nhds.mp (hs (haS ha')) univ univ_mem
  have hyX : y ∈ X := ⟨hSB hy, fun h ↦ hyn h.2⟩
  have hxu : X ⊆ U := hX.subset_left_of_subset_union
    (isOpen_interior.union isOpen_interior) (isOpen_interior.inter isOpen_interior)
    hd hcov ⟨y, hyX, .inr (hj (hS' ▸ (show y ∈ S \ T from ⟨hy, hyn⟩)))⟩
  refine ⟨!i, !j, ?_⟩
  rw [sheetSide_not, sheetSide_not]
  rintro x ⟨hx, hxi, hxj⟩
  by_contra h
  exact (hxu ⟨hx, h⟩).elim (fun hi ↦ hxi (interior_subset hi)) fun hj ↦ hxj (interior_subset hj)

open MeasureTheory
open scoped ENNReal symmDiff

/-- Simultaneous control of all four quadrants. A positive error tolerance
works on all sufficiently late approximants when the phases converge in
measure and no limiting quadrant is null. -/
public theorem eventually_four_sheet_quadrants
    {E ι : Type*} [MeasurableSpace E]
    (μ : Measure E) {l : Filter ι} {U A B : Set E} {P Q : ι → Set E}
    (hP : Tendsto (fun k ↦ μ (U ∩ (A ∆ P k))) l (𝓝 0))
    (hQ : Tendsto (fun k ↦ μ (U ∩ (B ∆ Q k))) l (𝓝 0))
    (hpos : ∀ i j, μ (U ∩ (sheetSide A i ∩ sheetSide B j)) ≠ 0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ k in l, ∀ i j,
      δ < μ (U ∩ (sheetSide (P k) i ∩ sheetSide (Q k) j)) := by
  let q := fun i j ↦ μ (U ∩ (sheetSide A i ∩ sheetSide B j))
  let m := min (min (q true true) (q true false)) (min (q false true) (q false false))
  have hp (i j) : 0 < q i j := pos_iff_ne_zero.mpr (hpos i j)
  have hm : 0 < m := lt_min (lt_min (hp _ _) (hp _ _)) (lt_min (hp _ _) (hp _ _))
  have hq : ∀ i j, m ≤ q i j := by
    intro i j
    cases i <;> cases j <;> simp [m]
  let δ := m / 2
  have hδ : 0 < δ := ENNReal.half_pos hm.ne'
  have hsum := hP.add hQ
  rw [zero_add] at hsum
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hsum.eventually_lt tendsto_const_nhds hδ] with k hk i j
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
  have hbound := (measure_mono (μ := μ) hsub).trans
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  by_contra! hn
  have hlt := ENNReal.add_lt_add hk (hn.trans_lt hεδ)
  exact (hq i j).not_gt (hbound.trans_lt (hlt.trans_eq (ENNReal.add_halves m)))

end LeanGeometry.Ilmanen1995
