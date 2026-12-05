module

public import LeanGeometry.Ilmanen1995.LongitudinalSquarePhase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # The C² inverse of an actual normalized chord phase -/

namespace LeanGeometry.Ilmanen1995

open Set Function Metric Topology Filter
open scoped ContDiff

local notation "J" => Icc (0 : ℝ) 1

private theorem exists_larger_open_interval_of_mem_Icc
    {U : Set ℝ} (hU : IsOpen U) (hJ : J ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ Ioo (-r) (1+r) ⊆ U := by
  have h0 : (0 : ℝ) ∈ U := hJ ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ U := hJ ⟨zero_le_one,le_rfl⟩
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h1)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro x hx
  by_cases h0x : x < 0
  · apply hR
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg h0x]
    linarith [hx.1,min_le_left r s]
  · by_cases h1x : 1 < x
    · apply hS
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr h1x)]
      linarith [hx.2,min_le_right r s]
    · exact hJ ⟨le_of_not_gt h0x,le_of_not_gt h1x⟩

/-- A smooth chord phase with positive derivative on the closed unit
interval has a smooth, positively oriented inverse on an open
neighborhood of that interval, including its endpoints. -/
public theorem exists_regular_closedPhaseInverse
    {q : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hJ : J ⊆ U)
    (hC : ContDiffOn ℝ 2 q U) (hDeriv : ∀ t ∈ J, 0 < deriv q t)
    (h0 : q 0 = 0) (h1 : q 1 = 1) :
    ∃ (V : Set ℝ) (k : ℝ → ℝ), IsOpen V ∧ J ⊆ V ∧ ContDiffOn ℝ 2 k V ∧
      MapsTo k J J ∧ StrictMonoOn k J ∧
      k 0 = 0 ∧ k 1 = 1 ∧
      (∀ t ∈ J, 0 < deriv k t) ∧
      (∀ t ∈ J, q (k t) = t) ∧ (∀ t ∈ J, k (q t) = t) := by
  let D := U ∩ deriv q ⁻¹' Ioi 0
  have hD : IsOpen D :=
    (hC.continuousOn_deriv_of_isOpen hU (by norm_num)).isOpen_inter_preimage hU isOpen_Ioi
  have hJD : J ⊆ D := fun x hx ↦ ⟨hJ hx,hDeriv x hx⟩
  obtain ⟨r,hr,hrD⟩ := exists_larger_open_interval_of_mem_Icc hD hJD
  let W := Ioo (-r) (1+r)
  have hW : IsOpen W := isOpen_Ioo
  have hJW : J ⊆ W := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr hr).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hr)⟩
  have hWU : W ⊆ U := hrD.trans inter_subset_left
  have hCW : ContinuousOn q W := hC.continuousOn.mono hWU
  have hMono : StrictMonoOn q W :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hCW (fun t ht ↦ (hrD (interior_subset ht)).2)
  have hOpen : IsOpenMap (W.domRestrict q) := by
    intro A hA
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    let B := (Subtype.val : W → ℝ) '' A
    have hB : IsOpen B := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hA
    have hBW : B ⊆ W := by rintro _ ⟨z,_,rfl⟩; exact z.property
    have hBx : x.val ∈ B := mem_image_of_mem _ hx
    obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hBx)
    let a := x.val-ρ/2
    let b := x.val+ρ/2
    have ha : a < x.val := sub_lt_self _ (half_pos hρ)
    have hb : x.val < b := lt_add_of_pos_right _ (half_pos hρ)
    have hI : Icc a b ⊆ B := by
      apply subset_trans ?_ hρB
      intro y hy
      rw [mem_ball,Real.dist_eq,abs_lt]
      change x.val-ρ/2 ≤ y ∧ y ≤ x.val+ρ/2 at hy
      constructor <;> linarith [hy.1,hy.2]
    have haW := hBW (hI ⟨le_rfl,ha.le.trans hb.le⟩)
    have hbW := hBW (hI ⟨ha.le.trans hb.le,le_rfl⟩)
    have hQa := hMono haW x.property ha
    have hQb := hMono x.property hbW hb
    change (W.domRestrict q) '' A ∈ 𝓝 (q x.val)
    apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hQa,hQb⟩)
    intro y hy
    obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc (ha.le.trans hb.le)
      (hCW.mono (hI.trans hBW)) (show y ∈ Icc (q a) (q b) from ⟨hy.1.le,hy.2.le⟩)
    obtain ⟨u,hu,huEq⟩ := hI ht
    exact ⟨u,hu,congrArg q huEq |>.trans hEq⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hMono.injOn.toPartialEquiv q W) hCW hOpen hW
  have heSource : e.source = W := rfl
  have heTarget : e.target = q '' W := rfl
  have heQ : (e : ℝ → ℝ) = q := rfl
  have hMapQ : MapsTo q J J := by
    intro t ht
    have hm := (hMono.mono hJW).monotoneOn
    exact ⟨by simpa only [h0] using hm (show (0 : ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩) ht ht.1,
      by simpa only [h1] using hm ht (show (1 : ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩) ht.2⟩
  have hImageQ : J ⊆ q '' J := by
    simpa only [h0,h1] using intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one)
      (hCW.mono hJW)
  have hJe : J ⊆ e.target := by rw [heTarget]; exact hImageQ.trans (image_mono hJW)
  have hMapK : MapsTo e.symm J J := by
    intro t ht
    obtain ⟨x,hx,hEq⟩ := hImageQ ht
    have hq : e x = t := hEq
    rw [← hq,e.left_inv (heSource.symm ▸ hJW hx)]
    exact hx
  have hCs (t : ℝ) (ht : t ∈ e.target) : ContDiffAt ℝ 2 e.symm t := by
    have htW : e.symm t ∈ W := heSource ▸ e.map_target ht
    have hDpos : 0 < deriv q (e.symm t) := (hrD htW).2
    have hc : ContDiffAt ℝ 2 q (e.symm t) := (hC _ (hWU htW)).contDiffAt (hU.mem_nhds (hWU htW))
    have hδ : HasDerivAt q (deriv q (e.symm t)) (e.symm t) :=
      (hc.differentiableAt (by norm_num)).hasDerivAt
    exact e.contDiffAt_symm_deriv hDpos.ne' ht hδ hc
  refine ⟨e.target,e.symm,e.open_target,hJe,(fun t ht ↦ (hCs t ht).contDiffWithinAt),
    hMapK,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    by_contra h
    have he := hMono.monotoneOn (hJW (hMapK hy)) (hJW (hMapK hx)) (le_of_not_gt h)
    change e (e.symm y) ≤ e (e.symm x) at he
    rw [e.right_inv (hJe hy),e.right_inv (hJe hx)] at he
    exact hxy.not_ge he
  · have hE : e 0 = 0 := h0
    simpa only [hE] using e.left_inv (x := 0) (heSource.symm ▸ hJW ⟨le_rfl,zero_le_one⟩)
  · have hE : e 1 = 1 := h1
    simpa only [hE] using e.left_inv (x := 1) (heSource.symm ▸ hJW ⟨zero_le_one,le_rfl⟩)
  · intro t ht
    have htW : e.symm t ∈ W := hJW (hMapK ht)
    have hDpos : 0 < deriv q (e.symm t) := (hrD htW).2
    have hc : ContDiffAt ℝ 2 q (e.symm t) := (hC _ (hWU htW)).contDiffAt (hU.mem_nhds (hWU htW))
    have hδ : HasDerivAt e (deriv q (e.symm t)) (e.symm t) :=
      (hc.differentiableAt (by norm_num)).hasDerivAt
    rw [(e.hasDerivAt_symm (hJe ht) hDpos.ne' hδ).deriv]
    exact inv_pos.mpr hDpos
  · exact fun t ht ↦ e.right_inv (hJe ht)
  · exact fun t ht ↦ e.left_inv (heSource.symm ▸ hJW ht)

end LeanGeometry.Ilmanen1995
