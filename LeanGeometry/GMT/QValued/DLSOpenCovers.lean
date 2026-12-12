module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Open covers for Hausdorff-null sets -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {E : Type*} [MetricSpace E] {A : Set E} {s : ℝ}

private theorem thicken_lt (hs : 0 < s) (hA : ediam A ≠ ∞) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ U : Set E, A ⊆ U ∧ IsOpen U ∧ ediam U ^ s ≤ ediam A ^ s + (δ:ℝ≥0∞) := by
  have hc : Continuous (fun r : ℝ≥0 => (ediam A + 2 * (r:ℝ≥0∞)) ^ s) := by
    simp_rw [two_mul]
    exact ENNReal.continuous_rpow_const.comp
      (continuous_const.add (ENNReal.continuous_coe.add ENNReal.continuous_coe))
  have hl : (ediam A + 2 * ((0:ℝ≥0):ℝ≥0∞)) ^ s < ediam A ^ s + (δ:ℝ≥0∞) := by
    simp only [ENNReal.coe_zero,mul_zero,add_zero]
    exact ENNReal.lt_add_right (ENNReal.rpow_lt_top_of_nonneg hs.le hA).ne
      (ENNReal.coe_ne_zero.mpr hδ.ne')
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioi 0).and
    (hc.continuousWithinAt.eventually (gt_mem_nhds hl))).exists
  exact ⟨_,self_subset_thickening (NNReal.coe_pos.mpr hr) A,isOpen_thickening,
    (ENNReal.rpow_le_rpow (ediam_thickening_le r) hs.le).trans hr'.le⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem dls_open_cover_of_hausdorff_null (hs : 0 < s) (hA : μH[s] A = 0)
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ U : ℕ → Set E, (∀ j, IsOpen (U j)) ∧ A ⊆ ⋃ j, U j ∧
      (∑' j, ediam (U j) ^ s) ≤ c := by
  have hhalf : 0 < c/2 := ENNReal.div_pos hc.ne' (by norm_num)
  rw [Measure.hausdorffMeasure_apply] at hA
  have h := (iSup₂_le_iff.mp hA.le 1 one_pos).trans_lt hhalf
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp h
  obtain ⟨ht,ht'⟩ := iInf_lt_iff.mp ht
  obtain ⟨hd,hcost⟩ := iInf_lt_iff.mp ht'
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable hhalf.ne' ℕ
  choose U hsub ho he using fun j => thicken_lt hs ((hd j).trans_lt ENNReal.one_lt_top).ne (hδ j)
  refine ⟨U,ho,ht.trans (iUnion_mono hsub),?_⟩
  have hle (j : ℕ) : ediam (t j) ^ s ≤ ⨆ _ : (t j).Nonempty, ediam (t j) ^ s := by
    rcases (t j).eq_empty_or_nonempty with hj|hj
    · simp [hj,ENNReal.zero_rpow_of_pos hs]
    exact le_iSup_of_le hj le_rfl
  refine (ENNReal.tsum_le_tsum he).trans ?_
  rw [ENNReal.tsum_add]
  exact (add_le_add ((ENNReal.tsum_le_tsum hle).trans hcost.le) hδ'.le).trans_eq
    (ENNReal.add_halves c)

end LeanGeometry.QValued
