module

public import LeanGeometry.GMT.QValued.DLSCubeMean

/-! # Normalization of the gap and cluster weights -/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E]
  {I : Type*} [Fintype I] {Q : ℕ} {r s D R : ℝ}

@[expose] def dlsWeights (w : I → ℝ) (i : I) : ℝ := w i / ∑ j, w j

variable {w v : I → ℝ}

theorem dlsWeights_nonneg (hw : ∀ i, 0 ≤ w i) (i : I) : 0 ≤ dlsWeights w i :=
  div_nonneg (hw i) (Finset.sum_nonneg fun j _ => hw j)

theorem dlsWeights_sum (hw : 0 < ∑ i, w i) : ∑ i, dlsWeights w i = 1 := by
  unfold dlsWeights
  rw [← Finset.sum_div,div_self hw.ne']

theorem dlsWeights_support (hw : 0 < ∑ i, w i) {i : I} (hi : 0 < dlsWeights w i) :
    0 < w i := (div_pos_iff_of_pos_right hw).mp hi

theorem dlsWeights_variation (hw : 0 < ∑ i, w i)
    (hv : 0 < ∑ i, v i) (hv' : ∀ i, 0 ≤ v i) :
    (∑ i, w i) * (∑ i, |dlsWeights w i - dlsWeights v i|) ≤
      2 * ∑ i, |w i - v i| := by
  let W := ∑ i, w i
  let V := ∑ i, v i
  have h (i : I) : W * |dlsWeights w i - dlsWeights v i| ≤
      |w i - v i| + |V-W| * dlsWeights v i := by
    have h₁ : W * dlsWeights w i = w i := mul_div_cancel₀ _ hw.ne'
    have h₂ : V * dlsWeights v i = v i := mul_div_cancel₀ _ hv.ne'
    have he : W * (dlsWeights w i - dlsWeights v i) = (w i - v i) + (V-W)*dlsWeights v i := by
      rw [mul_sub,h₁,sub_mul,h₂]
      ring
    have he' := abs_add_le (w i - v i) ((V-W)*dlsWeights v i)
    rw [abs_mul,abs_of_nonneg (dlsWeights_nonneg hv' i)] at he'
    rw [← he,abs_mul,abs_of_pos (show 0 < W from hw)] at he'
    exact he'
  have h' : |V-W| ≤ ∑ i, |w i - v i| := by
    rw [abs_sub_comm]
    unfold W V
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,dlsWeights_sum hv,mul_one,two_mul]
  exact add_le_add le_rfl h'

end LeanGeometry.QValued
