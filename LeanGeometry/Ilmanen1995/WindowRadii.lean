module

public import LeanGeometry.Ilmanen1995.WindowBudget
import Mathlib.Tactic.Linarith

/-! # Avoiding mass-bearing spheres in the limit of regular cuts -/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory Metric Function
open scoped ENNReal

/-- A single compact set of radii works throughout the sequence. Thus
even a limit of the chosen radii gives a continuity ball. -/
public theorem exists_compact_window_radii {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [SFinite μ] (p : E) {a : ℝ} (ha : 0 < a) :
    ∃ F : Set ℝ, IsCompact F ∧ F ⊆ Ioo 1 2 ∧ 1/2 < volume.real F ∧
      ∀ s ∈ F, μ (sphere p (a*s)) = 0 := by
  let bad := {s : ℝ | 0 < μ (sphere p (a*s))}
  have hc : bad.Countable := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion
      (As := fun s : ℝ ↦ sphere p (a*s)) (fun _ ↦ isClosed_sphere.measurableSet)
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    exact hij (mul_left_cancel₀ ha.ne' ((mem_sphere.mp hi).symm.trans (mem_sphere.mp hj)))
  have hv : ENNReal.ofReal (1/2) < volume (Ioo (1:ℝ) 2 \ bad) := by
    rw [measure_sdiff_null (hc.measure_zero volume),Real.volume_Ioo]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨F,hF,hc',hm⟩ := (MeasurableSet.diff measurableSet_Ioo hc.measurableSet).exists_lt_isCompact hv
  exact ⟨F,hc',hF.trans sdiff_subset,
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hc'.measure_lt_top.ne).mp hm,
    fun s hs ↦ nonpos_iff_eq_zero.mp (not_lt.mp (hF hs).2)⟩

end LeanGeometry.Ilmanen1995
