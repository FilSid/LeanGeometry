module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Removing singular cutoffs in the weighted weak equation

In Xu–Zhang §4 the error from differentiating a cutoff is a gradient
pairing. A pointwise square bound and vanishing cutoff energy let us
remove this error before passing to the weak equation on the full measure.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem norm_le_of_sq_le_mul {e a b δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : e ^ 2 ≤ a * b) (hδ : 0 < δ) :
    ‖e‖ ≤ δ * a + δ⁻¹ * b := by
  have hm : (δ * a) * (δ⁻¹ * b) = a * b := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hδ.ne', one_mul]
  refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hδ.le ha) (mul_nonneg (inv_nonneg.mpr hδ.le) hb))
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith only [he, hm, mul_nonneg ha hb, sq_nonneg (δ * a), sq_nonneg (δ⁻¹ * b)]

private theorem tendsto_integral_of_sq_le_mul {A : X → ℝ} {B E : ℕ → X → ℝ}
    (hA : Integrable A μ) (hA₀ : ∀ᵐ x ∂μ, 0 ≤ A x)
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hBlim : Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0))
    (hbound : ∀ j, ∀ᵐ x ∂μ, E j x ^ 2 ≤ A x * B j x) :
    Tendsto (fun j ↦ ∫ x, E j x ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hlt⟩ := exists_pos_mul_lt hε (∫ x, A x ∂μ)
  rw [mul_comm] at hlt
  have ht := (hBlim.const_mul δ⁻¹).const_add (δ * ∫ x, A x ∂μ)
  rw [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with j hj
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((hA.const_mul δ).add ((hB j).const_mul δ⁻¹)) ?_) ?_
  · filter_upwards [hA₀, hB₀ j, hbound j] with x ha hb he
    exact norm_le_of_sq_le_mul ha hb he hδ
  · simp only [Pi.add_apply]
    rw [integral_add (hA.const_mul δ) ((hB j).const_mul δ⁻¹), integral_const_mul, integral_const_mul]
    exact hj

/-- Pass from the cutoff integration by parts identities to the weak
equation. The total measure may be infinite. Only the two energy
densities in the square estimate and the main term need be integrable. -/
theorem integral_eq_zero_of_cutoff {H A : X → ℝ} {χ E B : ℕ → X → ℝ}
    (hH : Integrable H μ) (hχ : ∀ j, Measurable (χ j))
    (hχ₀ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hA : Integrable A μ) (hA₀ : ∀ᵐ x ∂μ, 0 ≤ A x)
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hBlim : Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0))
    (hE : ∀ j, AEStronglyMeasurable (E j) μ)
    (hbound : ∀ j, ∀ᵐ x ∂μ, E j x ^ 2 ≤ A x * B j x)
    (htest : ∀ j, (∫ x, χ j x * H x + E j x ∂μ) = 0) : (∫ x, H x ∂μ) = 0 := by
  have hχ' (j : ℕ) : ∀ᵐ x ∂μ, ‖χ j x‖ ≤ 1 := by
    filter_upwards [hχ₀ j] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hχH (j : ℕ) : Integrable (fun x ↦ χ j x * H x) μ :=
    hH.bdd_mul (hχ j).aestronglyMeasurable (hχ' j)
  have hmain : Tendsto (fun j ↦ ∫ x, χ j x * H x ∂μ) atTop (𝓝 (∫ x, H x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖H x‖)
      (fun j ↦ (hχH j).1) hH.norm ?_ ?_
    · intro j
      filter_upwards [hχ' j] with x hx
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · filter_upwards [hχlim] with x hx
      simpa only [one_mul] using hx.mul_const (H x)
  have he := tendsto_integral_of_sq_le_mul hA hA₀ hB hB₀ hBlim hbound
  have hlim := hmain.add he
  rw [add_zero] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ ?_))
  have hEj : Integrable (E j) μ := by
    apply (hA.add (hB j)).mono' (hE j)
    filter_upwards [hA₀, hB₀ j, hbound j] with x ha hb hx
    simpa only [Pi.add_apply, one_mul, inv_one] using norm_le_of_sq_le_mul ha hb hx zero_lt_one
  exact (htest j).symm.trans (integral_add (hχH j) hEj)

end LeanGeometry.Kahler
