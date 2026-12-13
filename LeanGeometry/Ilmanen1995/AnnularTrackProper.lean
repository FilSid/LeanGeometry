module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-! # Properness from a locally uniform annular material speed bound

A point must cross the full annulus before entering an ambient compact set
from beyond it. A bound on the material speed only during the crossing
prevents this over sufficiently short time intervals.
-/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped Interval

private theorem exists_Icc_crossing {f : ℝ → ℝ} {a b l u : ℝ}
    (hab : a ≤ b) (hu : l < u) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ l) (hb : u ≤ f b) :
    ∃ r s, a ≤ r ∧ r ≤ s ∧ s ≤ b ∧ f r = l ∧ f s = u ∧
      ∀ t ∈ Icc r s, f t ∈ Icc l u := by
  let U := Icc a b ∩ f ⁻¹' Ici u
  have hU : IsCompact U := hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc u
  obtain ⟨s, hs, hsMin⟩ := hU.exists_isMinOn ⟨b, ⟨hab, le_rfl⟩, hb⟩ continuous_id.continuousOn
  have hsI : s ∈ Icc a b := hs.1
  have hsEq : f s = u := by
    refine le_antisymm ?_ hs.2
    obtain ⟨z, hz, hzEq⟩ := intermediate_value_Icc hsI.1
      (hf.mono (Icc_subset_Icc_right hsI.2)) (show u ∈ Icc (f a) (f s) from ⟨ha.trans hu.le, hs.2⟩)
    have hsz : s ≤ z := isMinOn_iff.mp hsMin z ⟨⟨hz.1, hz.2.trans hsI.2⟩, hzEq.ge⟩
    exact (le_antisymm hsz hz.2 ▸ hzEq).le
  let L := Icc a s ∩ f ⁻¹' Iic l
  have hL : IsCompact L := (hf.mono (Icc_subset_Icc_right hsI.2)).lowerSemicontinuousOn
    |>.isCompact_inter_preimage_Iic isCompact_Icc l
  obtain ⟨r, hr, hrMax⟩ := hL.exists_isMaxOn ⟨a, ⟨le_rfl, hsI.1⟩, ha⟩ continuous_id.continuousOn
  have hrI : r ∈ Icc a s := hr.1
  have hrEq : f r = l := by
    refine le_antisymm hr.2 ?_
    obtain ⟨z, hz, hzEq⟩ := intermediate_value_Icc hrI.2
      (hf.mono (Icc_subset_Icc hrI.1 hsI.2)) (show l ∈ Icc (f r) (f s) from ⟨hr.2, hsEq ▸ hu.le⟩)
    have hzr : z ≤ r := isMaxOn_iff.mp hrMax z ⟨⟨hrI.1.trans hz.1, hz.2⟩, hzEq.le⟩
    exact (le_antisymm hzr hz.1 ▸ hzEq).ge
  refine ⟨r, s, hrI.1, hrI.2, hsI.2, hrEq, hsEq, fun t ht ↦ ⟨?_, ?_⟩⟩
  · by_contra! hlt
    have htr : t ≤ r := isMaxOn_iff.mp hrMax t ⟨⟨hrI.1.trans ht.1, ht.2⟩, hlt.le⟩
    obtain rfl := le_antisymm htr ht.1
    exact hlt.ne hrEq
  · by_contra! hgt
    have hst : s ≤ t := isMinOn_iff.mp hsMin t ⟨⟨hrI.1.trans ht.1, ht.2.trans hsI.2⟩, hgt.le⟩
    obtain rfl := le_antisymm ht.2 hst
    exact hgt.ne' hsEq

private theorem annular_crossing_time_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : ℝ → E} {a b R C : ℝ} {y : E} (hC : 0 ≤ C)
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) (hf : ContinuousOn f I)
    (hsep : (dist (f a) y ≤ R ∧ R + 1 ≤ dist (f b) y) ∨
      (R + 1 ≤ dist (f a) y ∧ dist (f b) y ≤ R))
    (hspeed : ∀ t ∈ Icc a b, dist (f t) y ∈ Icc R (R + 1) →
      DifferentiableWithinAt ℝ f I t ∧ ‖derivWithin f I t‖ ≤ C) :
    1 ≤ C * (b - a) := by
  let d := fun t ↦ dist (f t) y
  have hd : ContinuousOn d (Icc a b) := (continuous_id.dist continuous_const).comp_continuousOn
    (hf.mono hsub)
  have hseg : ∃ r s, a ≤ r ∧ r ≤ s ∧ s ≤ b ∧ 1 ≤ dist (f s) (f r) ∧
      ∀ t ∈ Icc r s, d t ∈ Icc R (R + 1) := by
    rcases hsep with h | h
    · obtain ⟨r, s, har, hrs, hsb, hr, hs, hseg⟩ :=
        exists_Icc_crossing hab (show R < R + 1 by linarith) hd h.1 h.2
      refine ⟨r, s, har, hrs, hsb, ?_, hseg⟩
      have htri := dist_triangle (f s) (f r) y
      change dist (f r) y = R at hr
      change dist (f s) y = R + 1 at hs
      linarith
    · have ha : -d a ≤ -(R + 1) := neg_le_neg h.1
      have hb : -R ≤ -d b := neg_le_neg h.2
      obtain ⟨r, s, har, hrs, hsb, hr, hs, hseg⟩ :=
        exists_Icc_crossing hab (show -(R + 1) < -R by linarith) hd.neg ha hb
      refine ⟨r, s, har, hrs, hsb, ?_, fun t ht ↦ ?_⟩
      · have htri := dist_triangle (f r) (f s) y
        rw [dist_comm (f r) (f s)] at htri
        have hr' : dist (f r) y = R + 1 := neg_injective hr
        have hs' : dist (f s) y = R := neg_injective hs
        linarith
      · exact ⟨neg_le_neg_iff.mp (hseg t ht).2, neg_le_neg_iff.mp (hseg t ht).1⟩
  obtain ⟨r, s, har, hrs, hsb, hdiff, hseg⟩ := hseg
  have hsegSub : Icc r s ⊆ Icc a b := Icc_subset_Icc har hsb
  have hslope (t : ℝ) (ht : t ∈ Icc r s) := hspeed t (hsegSub ht) (hseg t ht)
  have hmean := (convex_Icc r s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hslope t ht).1.hasDerivWithinAt.mono (hsegSub.trans hsub))
    (fun t ht ↦ (hslope t ht).2) (left_mem_Icc.2 hrs) (right_mem_Icc.2 hrs)
  rw [← dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrs)] at hmean
  exact (hdiff.trans hmean).trans (mul_le_mul_of_nonneg_left (by linarith) hC)

variable {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- During a sufficiently short relative time window, the preimages of the
closed inner ball lie in the compact preimage of the enlarged ball at the
reference time. The derivative bound is used only in the closed annulus. -/
public theorem exists_compact_material_set_near_time_of_annular_speed
    {I : Set ℝ} (hI : OrdConnected I) {F : ℝ → M → E} {s : ℝ} (hs : s ∈ I)
    (hSlice : IsProperMap (F s)) (hCont : ∀ x, ContinuousOn (fun t ↦ F t x) I)
    (y : E) {R δ C : ℝ} (hC : 0 ≤ C) (hsmall : C * δ < 1)
    (hspeed : ∀ t ∈ I, |t - s| ≤ δ → ∀ x,
      dist (F t x) y ∈ Icc R (R + 1) →
      DifferentiableWithinAt ℝ (fun v ↦ F v x) I t ∧ ‖derivWithin (fun v ↦ F v x) I t‖ ≤ C) :
    ∃ K : Set M, IsCompact K ∧ ∀ t ∈ I, |t - s| ≤ δ → ∀ x,
      F t x ∈ Metric.closedBall y R → x ∈ K := by
  refine ⟨F s ⁻¹' Metric.closedBall y (R + 1),
    hSlice.isCompact_preimage (isCompact_closedBall y (R + 1)), ?_⟩
  intro t ht hts x hx
  change dist (F t x) y ≤ R at hx
  change dist (F s x) y ≤ R + 1
  by_contra! hfar
  have hseg : Icc (min t s) (max t s) ⊆ I := hI.uIcc_subset ht hs
  have hwindow (v : ℝ) (hv : v ∈ Icc (min t s) (max t s)) : |v - s| ≤ δ := by
    rcases le_total t s with h | h
    · simp only [min_eq_left h, max_eq_right h] at hv
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hts
      linarith [hv.1]
    · simp only [min_eq_right h, max_eq_left h] at hv
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hts
      linarith [hv.2]
  have hsep : (dist (F (min t s) x) y ≤ R ∧ R + 1 ≤ dist (F (max t s) x) y) ∨
      (R + 1 ≤ dist (F (min t s) x) y ∧ dist (F (max t s) x) y ≤ R) := by
    rcases le_total t s with h | h
    · simp only [min_eq_left h, max_eq_right h]
      exact Or.inl ⟨hx, hfar.le⟩
    · simp only [min_eq_right h, max_eq_left h]
      exact Or.inr ⟨hfar.le, hx⟩
  have hcross := annular_crossing_time_le hC (min_le_max (a := t) (b := s)) hseg (hCont x) hsep
    (fun v hv ↦ hspeed v (hseg hv) (hwindow v hv) x)
  rw [max_sub_min_eq_abs, abs_sub_comm s t] at hcross
  exact (hcross.trans (mul_le_mul_of_nonneg_left hts hC)).not_gt hsmall

/-- A compact relative time window has a common compact material region if
there is a position-independent speed bound in the annulus near every time. -/
public theorem exists_compact_material_set_on_compact_window_of_annular_speed
    {I : Set ℝ} (hI : OrdConnected I) {F : ℝ → M → E}
    (hSlice : ∀ s : I, IsProperMap (F s)) (hCont : ∀ x, ContinuousOn (fun t ↦ F t x) I)
    (y : E) (R : ℝ)
    (hspeed : ∀ s : I, ∃ δ > 0, ∃ C ≥ 0, ∀ t ∈ I, |t - s| ≤ δ → ∀ x,
      dist (F t x) y ∈ Icc R (R + 1) →
      DifferentiableWithinAt ℝ (fun v ↦ F v x) I t ∧ ‖derivWithin (fun v ↦ F v x) I t‖ ≤ C)
    {W : Set I} (hW : IsCompact W) :
    ∃ K : Set M, IsCompact K ∧ ∀ t ∈ W, ∀ x, F t x ∈ Metric.closedBall y R → x ∈ K := by
  classical
  choose δ hδ C hC hspeed using hspeed
  let r : I → ℝ := fun s ↦ min (δ s) (1 / (C s + 1))
  have hdenom (s : I) : 0 < C s + 1 := by linarith [hC s]
  have hr (s : I) : 0 < r s := lt_min (hδ s) (div_pos zero_lt_one (hdenom s))
  have hlocal (s : I) : ∃ K : Set M, IsCompact K ∧ ∀ t ∈ I, |t - s| ≤ r s → ∀ x,
      F t x ∈ Metric.closedBall y R → x ∈ K := by
    apply exists_compact_material_set_near_time_of_annular_speed hI s.property
      (hSlice s) hCont y (hC s)
    · calc
        C s * r s ≤ C s * (1 / (C s + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (hC s)
        _ = C s / (C s + 1) := by rw [mul_one_div]
        _ < 1 := (div_lt_iff₀ (hdenom s)).2 (by linarith)
    · exact fun t ht h ↦ hspeed s t ht (h.trans (min_le_left _ _))
  choose K hK hregion using hlocal
  let U : I → Set I := fun s ↦ Subtype.val ⁻¹' Metric.ball (s : ℝ) (r s)
  have hU : W ⊆ ⋃ s, U s := fun t _ ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr t)⟩
  obtain ⟨cover, hcover⟩ := hW.elim_finite_subcover U
    (fun _ ↦ Metric.isOpen_ball.preimage continuous_subtype_val) hU
  refine ⟨⋃ s ∈ cover, K s, cover.isCompact_biUnion (fun s _ ↦ hK s), ?_⟩
  intro t ht x hx
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hcover ht)
  have hrad : |(t : ℝ) - s| < r s := by simpa only [U, mem_preimage, Metric.mem_ball, Real.dist_eq] using hts
  exact mem_iUnion₂.mpr ⟨s, hs, hregion s t t.property hrad.le x hx⟩

/-- Properness of the track relative to its time interval follows from joint
continuity, slice properness, and locally uniform annular speed. A one-sided
initial time is allowed and uses the derivative within the time interval. -/
public theorem isProperMap_relative_track_of_annular_speed
    {I : Set ℝ} (hI : OrdConnected I) {F : ℝ → M → E}
    (hSlice : ∀ s : I, IsProperMap (F s))
    (hCont : Continuous (fun p : I × M ↦ (p.1, F p.1 p.2)))
    (hspeed : ∀ s : I, ∀ R ≥ 0, ∃ δ > 0, ∃ C ≥ 0, ∀ t ∈ I, |t - s| ≤ δ → ∀ x,
      ‖F t x‖ ∈ Icc R (R + 1) →
      DifferentiableWithinAt ℝ (fun v ↦ F v x) I t ∧ ‖derivWithin (fun v ↦ F v x) I t‖ ≤ C) :
    IsProperMap (fun p : I × M ↦ (p.1, F p.1 p.2)) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hCont, ?_⟩
  intro Q hQ
  have hW := hQ.image continuous_fst
  obtain ⟨R, hR⟩ := (hQ.image continuous_snd).isBounded.exists_norm_le
  have hContSlice (x : M) : ContinuousOn (fun t ↦ F t x) I :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_snd.comp (hCont.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨K, hK, hregion⟩ := exists_compact_material_set_on_compact_window_of_annular_speed
    hI hSlice hContSlice 0 (max R 0) (by simpa only [dist_zero_right] using fun s ↦ hspeed s (max R 0) (le_max_right _ _)) hW
  refine (hW.prod hK).of_isClosed_subset (hQ.isClosed.preimage hCont) ?_
  intro p hp
  have ht : p.1 ∈ Prod.fst '' Q := ⟨(p.1, F p.1 p.2), hp, rfl⟩
  have hx : ‖F p.1 p.2‖ ≤ R := hR _ ⟨(p.1, F p.1 p.2), hp, rfl⟩
  exact ⟨ht, hregion p.1 ht p.2 (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hx.trans (le_max_left R 0)))⟩

end LeanGeometry.Ilmanen1995
