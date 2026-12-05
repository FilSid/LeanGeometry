module

public import LeanGeometry.Ilmanen1995.ComplementCrosscut
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A proper planar segment joining two parts of the complement -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Metric
open scoped Topology

local notation "Plane" => ℝ × ℝ

private abbrev axisPoint (x : ℝ) : Plane := (x, 0)
private abbrev slit (a b : ℝ) : Set Plane := Icc a b ×ˢ ({0} : Set ℝ)

private noncomputable def binaryLabel (P : Set Plane) (z : Plane) : ℝ := by
  classical
  exact if z ∈ P then 1 else 0

private theorem binaryLabel_local
    {P N : Set Plane} (hPo : IsOpen P) (hNo : IsOpen N) (hDis : Disjoint P N)
    {z : Plane} (hz : z ∈ P ∪ N) :
    binaryLabel P =ᶠ[𝓝 z] fun _ ↦ binaryLabel P z := by
  classical
  rcases hz with hz | hz
  · filter_upwards [hPo.mem_nhds hz] with w hw
    simp [binaryLabel, hz, hw]
  · filter_upwards [hNo.mem_nhds hz] with w hw
    have hz' : z ∉ P := fun h ↦ disjoint_left.mp hDis h hz
    have hw' : w ∉ P := fun h ↦ disjoint_left.mp hDis h hw
    simp [binaryLabel, hz', hw']

private def signedStrip (δ : ℝ → ℝ) (a b s : ℝ) : Set Plane :=
  {z | z.1 ∈ Ioo a b ∧ 0 < s*z.2 ∧ s*z.2 < δ z.1}

private theorem isConnected_signedStrip {δ : ℝ → ℝ} (hδ : Continuous δ) {a b s : ℝ}
    (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < δ x) (hs : s = 1 ∨ s = -1) :
    IsConnected (signedStrip δ a b s) := by
  let F (z : Plane) : Plane := (z.1, s*(z.2*δ z.1))
  have hF : Continuous F :=
    continuous_fst.prodMk (continuous_const.mul (continuous_snd.mul (hδ.comp continuous_fst)))
  have heq : F '' (Ioo a b ×ˢ Ioo (0 : ℝ) 1) = signedStrip δ a b s := by
    have hs2 : s*s = 1 := by rcases hs with rfl | rfl <;> norm_num
    ext z
    constructor
    · rintro ⟨⟨x,t⟩, ⟨hx,ht⟩, rfl⟩
      have h : s * (s * (t*δ x)) = t*δ x := by rw [← mul_assoc, hs2, one_mul]
      change x ∈ Ioo a b ∧ 0 < s * (s * (t * δ x)) ∧ s * (s * (t * δ x)) < δ x
      rw [h]
      exact ⟨hx, mul_pos ht.1 (hpos x hx), (mul_lt_mul_of_pos_right ht.2 (hpos x hx)).trans_eq (one_mul _)⟩
    · rintro ⟨hx,hz₁,hz₂⟩
      let t := s*z.2/δ z.1
      have hp := hpos z.1 hx
      refine ⟨(z.1,t),⟨hx,div_pos hz₁ hp,(div_lt_one hp).mpr hz₂⟩,Prod.ext rfl ?_⟩
      change s * ((s*z.2/δ z.1)*δ z.1) = z.2
      rw [div_mul_cancel₀ _ hp.ne', ← mul_assoc, hs2, one_mul]
  rw [← heq]
  exact ((isConnected_Ioo hab).prod (isConnected_Ioo zero_lt_one)).image F hF.continuousOn

private theorem signedStrip_subset_cut {A B : Set Plane} {a b : ℝ}
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    signedStrip (fun x ↦ infDist (axisPoint x) (A ∪ B)) a b s ⊆
      (A ∪ B)ᶜ \ slit a b := by
  intro z hz
  rcases hz with ⟨hx,hpos,hlt⟩
  have hsabs : |z.2| = s*z.2 := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hpos ⊢
      exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢
      exact abs_of_neg (neg_pos.mp hpos)
  have hdist : dist (axisPoint z.1) z = |z.2| := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, max_eq_right (abs_nonneg _)]
  refine ⟨fun hzC ↦ hlt.not_ge ?_,fun hzK ↦ hpos.ne' ?_⟩
  · have h := infDist_le_dist_of_mem hzC (x := axisPoint z.1)
    rwa [hdist, hsabs] at h
  · rw [mem_singleton_iff.mp hzK.2, mul_zero]

private theorem horizontalAxis_not_mem_slit_of_mem_domain
    {U : Set Plane} {a b : ℝ} (ha : axisPoint a ∉ U) (hb : axisPoint b ∉ U)
    {z : Plane} (hz : z ∈ U) (h : z ∈ slit a b) :
    z.1 ∈ Ioo a b ∧ z.2 = 0 := by
  have hy := mem_singleton_iff.mp h.2
  have ha' : z.1 ≠ a := fun hh ↦ ha ((show z = axisPoint a from Prod.ext hh hy) ▸ hz)
  have hb' : z.1 ≠ b := fun hh ↦ hb ((show z = axisPoint b from Prod.ext hh hy) ▸ hz)
  exact ⟨⟨lt_of_le_of_ne h.1.1 ha'.symm,lt_of_le_of_ne h.1.2 hb'⟩, hy⟩

private theorem binaryLabel_eq_const_on_strip
    {A B P N : Set Plane} (hA : IsClosed A) (hB : IsClosed B) (hBne : B.Nonempty)
    {a b : ℝ} (hab : a < b) (hInside : ∀ x ∈ Ioo a b, axisPoint x ∉ A ∪ B)
    (hPo : IsOpen P) (hNo : IsOpen N) (hDis : Disjoint P N)
    (hUnion : (A ∪ B)ᶜ \ slit a b = P ∪ N)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      ∀ z ∈ signedStrip (fun x ↦ infDist (axisPoint x) (A ∪ B)) a b s, binaryLabel P z = c := by
  classical
  let δ := fun x ↦ infDist (axisPoint x) (A ∪ B)
  have hδ : Continuous δ := continuous_infDist_pt (s := A ∪ B) |>.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)))
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < δ x :=
    ((hA.union hB).notMem_iff_infDist_pos (hBne.mono subset_union_right)).mp (hInside x hx)
  have hConn := isConnected_signedStrip hδ hab hpos hs
  rcases hConn.isPreconnected.subset_or_subset hPo hNo hDis
    (hUnion ▸ signedStrip_subset_cut hs) with h | h
  · exact ⟨1, Or.inr rfl, fun z hz ↦ by simp [binaryLabel, h hz]⟩
  · refine ⟨0, Or.inl rfl, fun z hz ↦ ?_⟩
    have hz' : z ∉ P := fun hh ↦ disjoint_left.mp hDis hh (h hz)
    simp [binaryLabel, hz']

private theorem at_axis_eventually_in_band
    {δ : ℝ → ℝ} (hδ : Continuous δ) {a b : ℝ} {z : Plane}
    (hx : z.1 ∈ Ioo a b) (hy : z.2 = 0) (hp : 0 < δ z.1) :
    ∀ᶠ w in 𝓝 z, w.1 ∈ Ioo a b ∧ |w.2| < δ w.1 := by
  have hI : ∀ᶠ w : Plane in 𝓝 z, w.1 ∈ Ioo a b :=
    (continuous_fst.continuousAt (x := z)) (isOpen_Ioo.mem_nhds hx)
  have hB : ∀ᶠ w in 𝓝 z, |w.2| < δ w.1 :=
    continuous_snd.abs.continuousAt.eventually_lt (hδ.comp continuous_fst).continuousAt
      (by rwa [hy, abs_zero])
  exact hI.and hB

private theorem horizontal_traces_ne_of_separation
    {U P N : Set Plane} {δ : ℝ → ℝ} (hδ : Continuous δ) {a b cPlus cMinus : ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < δ x) (hU : IsConnected U)
    (ha : axisPoint a ∉ U) (hb : axisPoint b ∉ U)
    (hPo : IsOpen P) (hNo : IsOpen N) (hDis : Disjoint P N)
    (hP : P.Nonempty) (hN : N.Nonempty) (hUnion : U \ slit a b = P ∪ N)
    (hPlus : ∀ z ∈ signedStrip δ a b 1, binaryLabel P z = cPlus)
    (hMinus : ∀ z ∈ signedStrip δ a b (-1), binaryLabel P z = cMinus) :
    cPlus ≠ cMinus := by
  classical
  intro hc
  let label (z : Plane) := if z ∈ slit a b then cPlus else binaryLabel P z
  have hLocal (z : Plane) (hz : z ∈ U) : label =ᶠ[𝓝 z] fun _ ↦ label z := by
    by_cases hK : z ∈ slit a b
    · obtain ⟨hx,hy⟩ := horizontalAxis_not_mem_slit_of_mem_domain ha hb hz hK
      filter_upwards [at_axis_eventually_in_band hδ hx hy (hpos _ hx)] with w hw
      by_cases hz0 : w.2 = 0
      · change (if w ∈ slit a b then cPlus else binaryLabel P w) =
          (if z ∈ slit a b then cPlus else binaryLabel P z)
        rw [ite_eq_left hK, ite_eq_left (show w ∈ slit a b from ⟨Ioo_subset_Icc_self hw.1, hz0⟩)]
      · have hwK : w ∉ slit a b := fun hh ↦ hz0 hh.2
        have h' : binaryLabel P w = cPlus := by
          rcases lt_or_gt_of_ne hz0 with h | h
          · apply (hMinus w ?_).trans hc.symm
            change w.1 ∈ Ioo a b ∧ 0 < -1*w.2 ∧ -1*w.2 < δ w.1
            exact ⟨hw.1, by simpa using (neg_pos.mpr h), by simpa [abs_of_neg h] using hw.2⟩
          · apply hPlus w
            change w.1 ∈ Ioo a b ∧ 0 < 1*w.2 ∧ 1*w.2 < δ w.1
            exact ⟨hw.1, by simpa using h, by simpa [abs_of_pos h] using hw.2⟩
        change (if w ∈ slit a b then cPlus else binaryLabel P w) =
          (if z ∈ slit a b then cPlus else binaryLabel P z)
        rw [ite_eq_left hK, ite_eq_right hwK, h']
    · have hPN : z ∈ P ∪ N := hUnion ▸ (show z ∈ U \ slit a b from ⟨hz,hK⟩)
      filter_upwards [(hPo.union hNo).mem_nhds hPN, binaryLabel_local hPo hNo hDis hPN] with w hw hl
      have hwK : w ∉ slit a b := (show w ∈ U \ slit a b from hUnion.symm ▸ hw).2
      simpa only [label, ite_eq_right hK, ite_eq_right hwK] using hl
  have hCont : ContinuousOn label U := fun z hz ↦
    (ContinuousAt.congr continuousAt_const (hLocal z hz).symm).continuousWithinAt
  obtain ⟨p,hp⟩ := hP
  obtain ⟨q,hq⟩ := hN
  have hPcut : p ∈ U \ slit a b := hUnion.symm ▸ Or.inl hp
  have hQcut : q ∈ U \ slit a b := hUnion.symm ▸ Or.inr hq
  have h1 : p ∈ U ∩ label ⁻¹' Ioi (1 / 2 : ℝ) := by
    refine ⟨hPcut.1, ?_⟩
    change 1 / 2 < label p
    change 1 / 2 < (if p ∈ slit a b then cPlus else binaryLabel P p)
    rw [ite_eq_right hPcut.2, binaryLabel, ite_eq_left hp]
    norm_num
  have h0 : q ∈ U ∩ label ⁻¹' Iio (1 / 2 : ℝ) := by
    refine ⟨hQcut.1, ?_⟩
    change label q < 1 / 2
    have hq' : q ∉ P := fun h ↦ disjoint_left.mp hDis h hq
    change (if q ∈ slit a b then cPlus else binaryLabel P q) < 1 / 2
    rw [ite_eq_right hQcut.2, binaryLabel, ite_eq_right hq']
    norm_num
  have hlabel (z : Plane) (hz : z ∈ U) : label z ≠ 1 / 2 := by
    by_cases hzK : z ∈ slit a b
    · obtain ⟨hx,hy⟩ := horizontalAxis_not_mem_slit_of_mem_domain ha hb hz hzK
      have hStrip : (z.1,δ z.1 / 2) ∈ signedStrip δ a b 1 := by
        change z.1 ∈ Ioo a b ∧ 0 < 1*(δ z.1/2) ∧ 1*(δ z.1/2) < δ z.1
        have h := hpos _ hx
        refine ⟨hx, by linarith, by linarith⟩
      have hbin := (hPlus _ hStrip).symm
      change (if z ∈ slit a b then cPlus else binaryLabel P z) ≠ 1 / 2
      rw [ite_eq_left hzK, hbin]
      by_cases h : (z.1,δ z.1/2) ∈ P <;> norm_num [binaryLabel, h]
    · change (if z ∈ slit a b then cPlus else binaryLabel P z) ≠ 1 / 2
      rw [ite_eq_right hzK]
      by_cases h : z ∈ P <;> norm_num [binaryLabel, h]
  rcases hU.isPreconnected.mapsTo_Ioi_or_Iio hCont hlabel with h | h
  · exact (not_lt_of_ge (h hQcut.1).le) h0.2
  · exact (not_lt_of_ge (h hPcut.1).le) h1.2

private def reflectedPoint (s : ℝ) (z : Plane) : Plane := (z.1, s * |z.2|)

private theorem continuous_reflectedPoint (s : ℝ) : Continuous (reflectedPoint s) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd.abs)

private noncomputable def reflectedLabel (a b : ℝ) (P : Set Plane) (c s : ℝ) (z : Plane) : ℝ := by
  classical
  exact if z.2 = 0 ∧ z.1 ∈ Ioo a b then c else binaryLabel P (reflectedPoint s z)

private theorem reflectedLabel_local
    {U P N : Set Plane} {δ : ℝ → ℝ} (hδ : Continuous δ) {a b c s : ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < δ x) (ha : axisPoint a ∉ U) (hb : axisPoint b ∉ U)
    (hPo : IsOpen P) (hNo : IsOpen N) (hDis : Disjoint P N)
    (hUnion : U \ slit a b = P ∪ N) (hs : s = 1 ∨ s = -1)
    (hStrip : ∀ z ∈ signedStrip δ a b s, binaryLabel P z = c)
    {z : Plane} (hz : reflectedPoint s z ∈ U) :
    reflectedLabel a b P c s =ᶠ[𝓝 z] fun _ ↦ reflectedLabel a b P c s z := by
  classical
  have hs2 : s*s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  by_cases hK : reflectedPoint s z ∈ slit a b
  · obtain ⟨hx,hy⟩ := horizontalAxis_not_mem_slit_of_mem_domain ha hb hz hK
    have hz0 : z.2 = 0 := abs_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hs0)
    filter_upwards [at_axis_eventually_in_band hδ hx hz0 (hpos _ hx)] with w hw
    by_cases hw0 : w.2 = 0
    · rw [reflectedLabel, ite_eq_left ⟨hw0,hw.1⟩, reflectedLabel, ite_eq_left ⟨hz0,hx⟩]
    · have hT : reflectedPoint s w ∈ signedStrip δ a b s := by
        change w.1 ∈ Ioo a b ∧ 0 < s*(s*|w.2|) ∧ s*(s*|w.2|) < δ w.1
        rw [← mul_assoc, hs2, one_mul]
        exact ⟨hw.1, abs_pos.mpr hw0, hw.2⟩
      rw [reflectedLabel, ite_eq_right (fun h ↦ hw0 h.1), hStrip _ hT,
        reflectedLabel, ite_eq_left ⟨hz0,hx⟩]
  · have hzPN : reflectedPoint s z ∈ P ∪ N :=
      hUnion ▸ (show reflectedPoint s z ∈ U \ slit a b from ⟨hz,hK⟩)
    have hAt := (continuous_reflectedPoint s).continuousAt (x := z)
    filter_upwards [hAt ((hPo.union hNo).mem_nhds hzPN),
      (binaryLabel_local hPo hNo hDis hzPN).comp_tendsto hAt] with w hw hc
    have hNot (u : Plane) (hu : reflectedPoint s u ∈ P ∪ N) :
        ¬(u.2 = 0 ∧ u.1 ∈ Ioo a b) := by
      intro h
      have hK : reflectedPoint s u ∈ slit a b := by
        refine ⟨Ioo_subset_Icc_self h.2, ?_⟩
        simp [reflectedPoint, h.1]
      exact (show reflectedPoint s u ∈ U \ slit a b from hUnion.symm ▸ hu).2 hK
    simpa only [reflectedLabel, ite_eq_right (hNot _ hw), ite_eq_right (hNot _ hzPN), comp_apply] using hc

private theorem exists_crosscut_cutoff {A B : Set Plane}
    (hA : IsCompact A) (hB : IsClosed B) (hDis : Disjoint A B) :
    ∃ χ : C(Plane, ℝ), (∀ z ∈ A, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      (∀ z ∈ B, χ =ᶠ[𝓝 z] fun _ ↦ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → χ z = 0 := by
  obtain ⟨W,hWo,hAW,hWB,hWc⟩ := exists_open_between_and_isCompact_closure
    hA hB.isOpen_compl hDis.symm.subset_compl_left
  obtain ⟨V,hVo,hWV,hVB,hVc⟩ := exists_open_between_and_isCompact_closure hWc hB.isOpen_compl hWB
  obtain ⟨χ,hZero,hOne,_⟩ := exists_continuous_zero_one_of_isCompact' hWc hVo.isClosed_compl
    (disjoint_left.mpr fun _ hw hv ↦ hv (hWV hw))
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall 0).mp hVc.isBounded
  refine ⟨χ,?_,?_,R+1,?_⟩
  · intro z hz
    filter_upwards [hWo.mem_nhds (hAW hz)] with w hw
    exact hOne (subset_closure hw)
  · intro z hz
    have hzV : z ∈ (closure V)ᶜ := fun h ↦ hVB h hz
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzV] with w hw
    exact hZero (fun h ↦ hw (subset_closure h))
  · intro z hz
    apply hZero
    intro hzV
    have hh := mem_closedBall.mp (hR (subset_closure hzV))
    rw [dist_zero_right] at hh
    linarith

private abbrev circPro : ℝ → AddCircle (1 : ℝ) := (↑)

private theorem circPro_one : circPro 1 = 0 :=
  AddCircle.coe_period (1 : ℝ)

private theorem circPro_neg_one : circPro (-1) = 0 := by
  change (↑(-(1 : ℝ)) : AddCircle (1 : ℝ)) = 0
  rw [AddCircle.coe_neg]
  exact neg_eq_zero.mpr circPro_one

private theorem no_crosscut_axis_jump
    (G : C(Plane, AddCircle (1 : ℝ))) {a b jump : ℝ} (hab : a < b) (hJump : jump = 1 ∨ jump = -1)
    (χ : C(Plane, ℝ)) (ha : χ (axisPoint a) = 1) (hb : χ (axisPoint b) = 0)
    (hAx : ∀ x : ℝ, G (axisPoint x) = if x ∈ Ioo a b then circPro (jump * χ (axisPoint x)) else 0)
    (hExt : ∃ R : ℝ, ∀ z : Plane, R ≤ ‖z‖ → G z = 0) : False := by
  classical
  obtain ⟨R,hExt⟩ := hExt
  let L : ℝ := max (max |a| |b|) (max R 0) + 1
  have hLa : -L < a := by
    have h := le_trans (le_max_left |a| |b|) (le_max_left (max |a| |b|) (max R 0))
    have h' := neg_abs_le a
    dsimp [L]
    linarith
  have hLb : b < L := by
    have h := le_trans (le_max_right |a| |b|) (le_max_left (max |a| |b|) (max R 0))
    have h' := le_abs_self b
    dsimp [L]
    linarith
  have hRL : R ≤ L := by
    have := le_trans (le_max_left R 0) (le_max_right (max |a| |b|) (max R 0))
    dsimp [L]
    linarith
  have hL : 0 ≤ L := by
    have := le_trans (le_max_right R 0) (le_max_right (max |a| |b|) (max R 0))
    dsimp [L]
    linarith
  let Wl : Set Plane := {z | z.1 ≤ -L}
  let Wt : Set Plane := {z | L ≤ z.2}
  let Wr : Set Plane := {z | L ≤ z.1}
  let W := Wl ∪ Wt ∪ Wr
  have hWl : IsPreconnected Wl := ((convex_Iic (-L)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).isPreconnected
  have hWt : IsPreconnected Wt := ((convex_Ici L).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected
  have hWr : IsPreconnected Wr := ((convex_Ici L).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).isPreconnected
  have hWlt : IsPreconnected (Wl ∪ Wt) :=
    IsPreconnected.union (-L,L) (show (-L,L) ∈ Wl by change -L ≤ -L; exact le_rfl) (show (-L,L) ∈ Wt by change L ≤ L; exact le_rfl) hWl hWt
  have hW : IsPreconnected W := IsPreconnected.union (L,L)
    (Or.inr (show (L,L) ∈ Wt by change L ≤ L; exact le_rfl)) (show (L,L) ∈ Wr by change L ≤ L; exact le_rfl) hWlt hWr
  have hGW (z : Plane) (hz : z ∈ W) : G z = 0 := by
    apply hExt z
    apply hRL.trans
    rcases hz with (hz | hz) | hz
    · have hz' : -z.1 ≤ ‖z.1‖ := Real.norm_eq_abs _ ▸ neg_le_abs z.1
      have hn : L ≤ -z.1 := by linarith [show z.1 ≤ -L from hz]
      exact hn.trans (hz'.trans (norm_fst_le z))
    · exact (show L ≤ z.2 from hz).trans ((le_abs_self z.2).trans (by
        rw [← Real.norm_eq_abs]; exact norm_snd_le z))
    · exact (show L ≤ z.1 from hz).trans ((le_abs_self z.1).trans (by
        rw [← Real.norm_eq_abs]; exact norm_fst_le z))
  have hRight : axisPoint L ∈ W := Or.inr (by change L ≤ L; exact le_rfl)
  have hLeft : axisPoint (-L) ∈ W := Or.inl (Or.inl (by change -L ≤ -L; exact le_rfl))
  let : LocallyPathConnectedSpace Plane := LocallyPathConnectedSpace.of_bases
    (fun _ : Plane ↦ Metric.nhds_basis_ball) (fun z r hr ↦ (convex_ball z r).isPathConnected ⟨z,mem_ball_self hr⟩)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨lift,⟨hBase,hLift⟩,_⟩ := cov.existsUnique_continuousMap_lifts G (axisPoint L) 0
    (by rw [hGW _ hRight]; exact AddCircle.coe_zero 1)
  have hℓ (z : Plane) : circPro (lift z) = G z := congrFun hLift z
  have hSame : lift (axisPoint (-L)) = lift (axisPoint L) :=
    cov.constOn_of_comp hW lift.continuous.continuousOn
      (fun z hz w hw ↦ (hℓ z).trans ((hGW z hz).trans ((hGW w hw).symm.trans (hℓ w).symm))) hLeft hRight
  let φ (x : ℝ) := jump * χ (axisPoint (min (max x a) b))
  have hAxis : Continuous axisPoint := continuous_id.prodMk continuous_const
  have hφ : Continuous φ :=
    continuous_const.mul (χ.continuous.comp (hAxis.comp (continuous_id.max continuous_const |>.min continuous_const)))
  have hφ0 : ∀ x, circPro (φ x) = G (axisPoint x) := by
    intro x
    rw [hAx]
    by_cases hax : x ≤ a
    · rw [show φ x = jump by simp [φ,max_eq_right hax,min_eq_left hab.le,ha]]
      rw [ite_eq_right (fun h ↦ h.1.not_ge hax)]
      rcases hJump with rfl | rfl
      · exact circPro_one
      · exact circPro_neg_one
    · by_cases hbx : b ≤ x
      · rw [show φ x = 0 by simp [φ,max_eq_left (le_of_not_ge hax),min_eq_right hbx,hb]]
        rw [ite_eq_right (fun h ↦ h.2.not_ge hbx)]
        exact AddCircle.coe_zero 1
      · rw [show φ x = jump * χ (axisPoint x) by
          simp [φ,max_eq_left (le_of_not_ge hax),min_eq_left (le_of_not_ge hbx)]]
        rw [ite_eq_left (show x ∈ Ioo a b from ⟨lt_of_not_ge hax,lt_of_not_ge hbx⟩)]
  have heq : (fun x : ℝ ↦ lift (axisPoint x)) = φ :=
    cov.eq_of_comp_eq (lift.continuous.comp hAxis) hφ
      (funext fun x ↦ (hℓ _).trans (hφ0 x).symm) L
      (by rw [hBase]; simp [φ,max_eq_left (hab.le.trans hLb.le),min_eq_right hLb.le,hb])
  have hVal : φ (-L) = 0 := (congrFun heq (-L)).symm.trans (hSame.trans hBase)
  rw [show φ (-L) = jump by simp [φ,max_eq_right hLa.le,min_eq_left hab.le,ha]] at hVal
  rcases hJump with rfl | rfl <;> norm_num at hVal

private theorem reflectedLabel_binary {a b c s : ℝ} (P : Set Plane) (hc : c = 0 ∨ c = 1)
    (z : Plane) : reflectedLabel a b P c s z = 0 ∨ reflectedLabel a b P c s z = 1 := by
  classical
  unfold reflectedLabel
  split
  · exact hc
  · unfold binaryLabel
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem continuous_reflectedCircle
    {U P N : Set Plane} {δ : ℝ → ℝ} (hδ : Continuous δ) {a b c s : ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < δ x) (ha : axisPoint a ∉ U) (hb : axisPoint b ∉ U)
    (hPo : IsOpen P) (hNo : IsOpen N) (hDis : Disjoint P N)
    (hUnion : U \ slit a b = P ∪ N) (hs : s = 1 ∨ s = -1)
    (hc : c = 0 ∨ c = 1) (hStrip : ∀ z ∈ signedStrip δ a b s, binaryLabel P z = c)
    (χ : C(Plane, ℝ)) (hχ : ∀ z ∉ U, (χ =ᶠ[𝓝 z] fun _ ↦ 0) ∨ (χ =ᶠ[𝓝 z] fun _ ↦ 1)) :
    Continuous (fun z ↦ circPro (reflectedLabel a b P c s z * χ (reflectedPoint s z))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hR : ContinuousAt (reflectedPoint s) z := (continuous_reflectedPoint s).continuousAt
  have hCirc : Continuous circPro := AddCircle.continuous_mk' _
  have ht : ContinuousAt (fun w ↦ χ (reflectedPoint s w)) z := χ.continuous.continuousAt.comp hR
  by_cases hz : reflectedPoint s z ∈ U
  · have hL := reflectedLabel_local hδ hpos ha hb hPo hNo hDis hUnion hs hStrip hz
    have hC := hCirc.continuousAt.comp (continuousAt_const.mul ht : ContinuousAt
      (fun w ↦ reflectedLabel a b P c s z * χ (reflectedPoint s w)) z)
    refine hC.congr ?_
    filter_upwards [hL] with w hw
    change circPro (reflectedLabel a b P c s z * χ (reflectedPoint s w)) =
      circPro (reflectedLabel a b P c s w * χ (reflectedPoint s w))
    rw [hw]
  · have hC : ContinuousAt (fun _ : Plane ↦ (0 : AddCircle (1 : ℝ))) z := continuousAt_const
    refine hC.congr ?_
    rcases hχ _ hz with h | h
    · filter_upwards [h.comp_tendsto hR] with w hw
      change χ (reflectedPoint s w) = 0 at hw
      rw [hw,mul_zero]
      exact (AddCircle.coe_zero 1).symm
    · filter_upwards [h.comp_tendsto hR] with w hw
      change χ (reflectedPoint s w) = 1 at hw
      rw [hw,mul_one]
      rcases reflectedLabel_binary P hc w with hw | hw
      · rw [hw]; exact (AddCircle.coe_zero 1).symm
      · rw [hw]; exact circPro_one.symm

/-- A proper horizontal straight crosscut joining a compact closed part
of the planar complement to the disjoint closed rest preserves connectedness
of the actual domain. The proof detects a hypothetical separation by
lifting a circle-valued map. -/
public theorem isConnected_sdiff_horizontal_crosscut_of_compact_closed
    {A B : Set Plane} (hA : IsCompact A) (hB : IsClosed B) (hDis : Disjoint A B)
    {a b : ℝ} (hab : a < b) (hp : (a,0) ∈ A) (hq : (b,0) ∈ B)
    (hU : IsConnected (A ∪ B)ᶜ)
    (hInside : Ioo a b ×ˢ ({0} : Set ℝ) ⊆ (A ∪ B)ᶜ) :
    IsConnected ((A ∪ B)ᶜ \ (Icc a b ×ˢ ({0} : Set ℝ))) := by
  classical
  let U := (A ∪ B)ᶜ
  let V := U \ slit a b
  let δ (x : ℝ) := infDist (axisPoint x) (A ∪ B)
  have hInside' (x : ℝ) (hx : x ∈ Ioo a b) : axisPoint x ∈ U := hInside ⟨hx,rfl⟩
  have hδ : Continuous δ := continuous_infDist_pt (s := A ∪ B) |>.comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)))
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < δ x :=
    ((hA.isClosed.union hB).notMem_iff_infDist_pos ⟨(b,0),Or.inr hq⟩).mp (hInside' x hx)
  have hV : IsOpen V := (hA.isClosed.union hB).isOpen_compl.sdiff (isClosed_Icc.prod isClosed_singleton)
  have hVne : V.Nonempty :=
    ((isConnected_signedStrip hδ hab hpos (Or.inl rfl : (1:ℝ) = 1 ∨ _)).nonempty).mono
      (signedStrip_subset_cut (Or.inl rfl))
  refine ⟨hVne, ?_⟩
  by_contra hConn
  rw [isPreconnected_iff_subset_of_disjoint] at hConn
  push Not at hConn
  obtain ⟨P0,N0,hP0,hN0,hCover,hEmpty,hNotP,hNotN⟩ := hConn
  let P := V ∩ P0
  let N := V ∩ N0
  have hPo : IsOpen P := hV.inter hP0
  have hNo : IsOpen N := hV.inter hN0
  have hUnion : V = P ∪ N :=
    subset_antisymm (fun z hz ↦ (hCover hz).imp (fun hp ↦ ⟨hz,hp⟩) (fun hn ↦ ⟨hz,hn⟩))
      (union_subset inter_subset_left inter_subset_left)
  have hPN : Disjoint P N := by
    refine disjoint_left.mpr (fun z hz hzn ↦ ?_)
    exact (show z ∈ (∅ : Set Plane) from hEmpty ▸ ⟨hz.1,hz.2,hzn.2⟩).elim
  have hpne : P.Nonempty := by
    obtain ⟨z,hz,hn⟩ := not_subset.mp hNotN
    exact ⟨z,hz,(hCover hz).resolve_right hn⟩
  have hnne : N.Nonempty := by
    obtain ⟨z,hz,hh⟩ := not_subset.mp hNotP
    exact ⟨z,hz,(hCover hz).resolve_left hh⟩
  have hpU : axisPoint a ∉ U := fun h ↦ h (Or.inl hp)
  have hqU : axisPoint b ∉ U := fun h ↦ h (Or.inr hq)
  obtain ⟨cp,hcp,hPlus⟩ := binaryLabel_eq_const_on_strip hA.isClosed hB ⟨_,hq⟩ hab hInside'
    hPo hNo hPN hUnion (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
  obtain ⟨cm,hcm,hMinus⟩ := binaryLabel_eq_const_on_strip hA.isClosed hB ⟨_,hq⟩ hab hInside'
    hPo hNo hPN hUnion (Or.inr rfl : (-1 : ℝ) = 1 ∨ _)
  have hNe : cp ≠ cm :=
    horizontal_traces_ne_of_separation hδ hpos hU hpU hqU hPo hNo hPN hpne hnne hUnion hPlus hMinus
  have hJump : cp - cm = 1 ∨ cp - cm = -1 := by
    rcases hcp with hcp | hcp <;> rcases hcm with hcm | hcm
    · exact (hNe (hcp.trans hcm.symm)).elim
    · right; linarith
    · left; linarith
    · exact (hNe (hcp.trans hcm.symm)).elim
  obtain ⟨χ,hχA,hχB,R,hχR⟩ := exists_crosscut_cutoff hA hB hDis
  have hχ (z : Plane) (hz : z ∉ U) : (χ =ᶠ[𝓝 z] fun _ ↦ 0) ∨ (χ =ᶠ[𝓝 z] fun _ ↦ 1) := by
    have hs : z ∈ A ∪ B := not_not.mp hz
    exact hs.elim (fun h ↦ Or.inr (hχA z h)) (fun h ↦ Or.inl (hχB z h))
  let plus (z : Plane) := circPro (reflectedLabel a b P cp 1 z * χ (reflectedPoint 1 z))
  let minus (z : Plane) := circPro (reflectedLabel a b P cm (-1) z * χ (reflectedPoint (-1) z))
  have hCp : Continuous plus := continuous_reflectedCircle hδ hpos hpU hqU
    hPo hNo hPN hUnion (Or.inl rfl) hcp hPlus χ hχ
  have hCm : Continuous minus := continuous_reflectedCircle hδ hpos hpU hqU
    hPo hNo hPN hUnion (Or.inr rfl) hcm hMinus χ hχ
  let G : C(Plane, AddCircle (1 : ℝ)) := ⟨fun z ↦ plus z - minus z, hCp.sub hCm⟩
  refine no_crosscut_axis_jump G hab hJump χ (hχA _ hp).self_of_nhds (hχB _ hq).self_of_nhds ?_ ⟨R,?_⟩
  · intro x
    have hRef (s : ℝ) : reflectedPoint s (axisPoint x) = axisPoint x := by simp [reflectedPoint]
    change plus (axisPoint x) - minus (axisPoint x) = _
    by_cases hx : x ∈ Ioo a b
    · change circPro (reflectedLabel a b P cp 1 (axisPoint x) * χ (reflectedPoint 1 _)) -
        circPro (reflectedLabel a b P cm (-1) (axisPoint x) * χ (reflectedPoint (-1) _)) = _
      rw [hRef, hRef, reflectedLabel, reflectedLabel, ite_eq_left ⟨rfl,hx⟩, ite_eq_left ⟨rfl,hx⟩,
        ite_eq_left hx]
      change (↑(cp * χ (axisPoint x)) : AddCircle (1 : ℝ)) - (↑(cm * χ (axisPoint x)) : AddCircle (1 : ℝ)) =
        (↑((cp - cm)*χ (axisPoint x)) : AddCircle (1 : ℝ))
      rw [sub_mul, AddCircle.coe_sub]
    · change circPro (reflectedLabel a b P cp 1 (axisPoint x) * χ (reflectedPoint 1 _)) -
        circPro (reflectedLabel a b P cm (-1) (axisPoint x) * χ (reflectedPoint (-1) _)) = _
      rw [reflectedLabel, reflectedLabel, ite_eq_right (fun h ↦ hx h.2), ite_eq_right (fun h ↦ hx h.2),
        hRef, hRef, ite_eq_right hx, sub_self]
  · intro z hz
    have hNorm (s : ℝ) (hs : s = 1 ∨ s = -1) : ‖reflectedPoint s z‖ = ‖z‖ := by
      change max ‖z.1‖ ‖s * |z.2|‖ = max ‖z.1‖ ‖z.2‖
      rcases hs with rfl | rfl <;> simp [Real.norm_eq_abs,abs_abs]
    have hp0 := hχR (reflectedPoint 1 z) (by rwa [hNorm 1 (Or.inl rfl)])
    have hm0 := hχR (reflectedPoint (-1) z) (by rwa [hNorm (-1) (Or.inr rfl)])
    change circPro (reflectedLabel a b P cp 1 z * χ (reflectedPoint 1 z)) -
      circPro (reflectedLabel a b P cm (-1) z * χ (reflectedPoint (-1) z)) = 0
    rw [hp0,hm0,mul_zero,mul_zero,sub_self]

/-- A proper straight segment between distinct closed complementary
parts of a connected complex chart domain leaves the cut domain connected.
One part is compact, as for a bounded hole in the chart. -/
public theorem isConnected_sdiff_segment_of_compact_closed_crosscut
    {A B : Set ℂ} (hA : IsCompact A) (hB : IsClosed B) (hDis : Disjoint A B)
    {p q : ℂ} (hp : p ∈ A) (hq : q ∈ B) (hU : IsConnected (A ∪ B)ᶜ)
    (hInside : openSegment ℝ p q ⊆ (A ∪ B)ᶜ) :
    IsConnected ((A ∪ B)ᶜ \ segment ℝ p q) := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr (fun h ↦ disjoint_left.mp hDis hp (h ▸ hq))
  let e : ℂ ≃ₜ Plane := ((Homeomorph.subRight p).trans
    (Homeomorph.mulLeft₀ (q - p)⁻¹ (inv_ne_zero hne))).trans Complex.equivRealProdCLM.toHomeomorph
  have hLine (t : ℝ) : e (AffineMap.lineMap p q t) = axisPoint t := by
    change Complex.equivRealProdCLM ((q - p)⁻¹ * (AffineMap.lineMap p q t - p)) = (t,0)
    apply Complex.equivRealProdCLM.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply, Complex.equivRealProdCLM_symm_apply,
      AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul, mul_left_comm,
      inv_mul_cancel₀ hne, mul_one]
    simp
  have hP : e p = (0,0) := by simpa only [AffineMap.lineMap_apply_zero] using hLine 0
  have hQ : e q = (1,0) := by simpa only [AffineMap.lineMap_apply_one] using hLine 1
  have hClosed : e '' segment ℝ p q = slit 0 1 := by
    rw [segment_eq_image_lineMap, ← image_comp]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      change e (AffineMap.lineMap p q t) ∈ slit 0 1
      rw [hLine]
      exact ⟨ht,rfl⟩
    · rintro ⟨hx,hy⟩
      exact ⟨z.1,hx,(hLine _).trans (Prod.ext rfl (mem_singleton_iff.mp hy).symm)⟩
  have hOpen : e '' openSegment ℝ p q = Ioo (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    rw [openSegment_eq_image_lineMap, ← image_comp]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      change e (AffineMap.lineMap p q t) ∈ _
      rw [hLine]
      exact ⟨ht,rfl⟩
    · rintro ⟨hx,hy⟩
      exact ⟨z.1,hx,(hLine _).trans (Prod.ext rfl (mem_singleton_iff.mp hy).symm)⟩
  have hMapU : e '' (A ∪ B)ᶜ = (e '' A ∪ e '' B)ᶜ := by
    rw [image_compl_eq e.bijective, image_union]
  have hDis' : Disjoint (e '' A) (e '' B) := disjoint_image_of_injective e.injective hDis
  have hTop := isConnected_sdiff_horizontal_crosscut_of_compact_closed (hA.image e.continuous)
    (e.isClosedMap _ hB) hDis' zero_lt_one (hP ▸ mem_image_of_mem e hp) (hQ ▸ mem_image_of_mem e hq)
    (hMapU ▸ hU.image e e.continuous.continuousOn)
    (hOpen ▸ hMapU ▸ image_mono hInside)
  have hEq : e '' ((A ∪ B)ᶜ \ segment ℝ p q) = (e '' A ∪ e '' B)ᶜ \ slit 0 1 := by
    rw [image_sdiff e.injective, hMapU, hClosed]
  have hh : IsConnected (e '' ((A ∪ B)ᶜ \ segment ℝ p q)) := hEq.symm ▸ hTop
  have hpull := hh.image e.symm e.symm.continuous.continuousOn
  have hImg : e.symm '' (e '' ((A ∪ B)ᶜ \ segment ℝ p q)) = _ := e.toEquiv.symm_image_image _
  rwa [hImg] at hpull

/-- Join a compact hole to another component by a proper straight
crosscut, preserving connectedness of the open chart domain and merging
exactly the two endpoint components of its closed complement. -/
public theorem exists_connected_cut_merging_compact_complement_component
    {ι : Type*} [Finite ι] (K : ι → Set ℂ)
    (hK : ∀ i, IsClosed (K i)) (hConn : ∀ i, IsConnected (K i))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (i : ι) (hCompact : IsCompact (K i)) (hOther : ∃ j, i ≠ j)
    (hU : IsConnected (⋃ k, K k)ᶜ) :
    let U := (⋃ k, K k)ᶜ
    ∃ j, i ≠ j ∧ ∃ p ∈ K i ∩ frontier U, ∃ q ∈ K j ∩ frontier U,
      p ≠ q ∧ openSegment ℝ p q ⊆ U ∧ segment ℝ p q ∩ Uᶜ = {p,q} ∧
      Topology.IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) ∧
      IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) ∧
      IsConnected (U \ segment ℝ p q) ∧
      connectedComponentIn (U \ segment ℝ p q)ᶜ p = K i ∪ K j ∪ segment ℝ p q ∧
      ∀ k, k ≠ i → k ≠ j → ∀ z ∈ K k, connectedComponentIn (U \ segment ℝ p q)ᶜ z = K k := by
  classical
  intro U
  obtain ⟨j,hij,p,hp,q,hq,hne,hInside,hEnds,hEmb,hProp,hMerged,hSame⟩ :=
    exists_proper_segment_merging_a_compact_complement_component K hK hConn hDis i hCompact hOther
  let B := ⋃ k : {k : ι // k ≠ i}, K k.val
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun k ↦ hK k.val)
  have hD : Disjoint (K i) B := by
    refine disjoint_left.mpr ?_
    intro z hz hzB
    obtain ⟨k,hk⟩ := mem_iUnion.mp hzB
    exact disjoint_left.mp (hDis k.property) hk hz
  have hCover : K i ∪ B = ⋃ k, K k := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨i,hz⟩
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨k.val,hk⟩
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      by_cases h : k = i
      · exact Or.inl (h ▸ hk)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
  have hCut := isConnected_sdiff_segment_of_compact_closed_crosscut hCompact hB hD hp.1
    (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hq.1⟩) (hCover.symm ▸ hU) (hCover.symm ▸ hInside)
  rw [hCover] at hCut
  exact ⟨j,hij,p,hp,q,hq,hne,hInside,hEnds,hEmb,hProp,hCut,hMerged,hSame⟩

end LeanGeometry.Ilmanen1995
