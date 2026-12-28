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
open scoped Topology ENNReal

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

private theorem integrableOn_of_energy_limit {K : Set X}
    {U : X → ℝ} {S : ℕ → X → ℝ} {C : ℝ}
    (hS : ∀ j, Integrable (S j) μ) (hS₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ S j x)
    (hl : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j ↦ S j x) atTop (𝓝 (U x)))
    (hb : ∀ j, (∫ x, S j x ∂μ) ≤ C) : IntegrableOn U K μ := by
  have hm (j : ℕ) : AEStronglyMeasurable (S j) (μ.restrict K) := (hS j).1.restrict
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm hl, ?_⟩
  change (∫⁻ x in K, ‖U x‖ₑ ∂μ) < ⊤
  have hh : (∫⁻ x in K, ‖U x‖ₑ ∂μ) =
      ∫⁻ x in K, liminf (fun j ↦ ‖S j x‖ₑ) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hl] with x hx using hx.eNorm.liminf_eq.symm
  rw [hh]
  refine lt_of_le_of_lt ((lintegral_liminf_le' (fun j ↦ (hm j).aemeasurable.eNorm)).trans
    (liminf_le_of_frequently_le' (x := ENNReal.ofReal C) (.of_forall fun j ↦ ?_)))
    ENNReal.ofReal_lt_top
  refine (setLIntegral_le_lintegral _ _).trans
    (le_trans ?_ (ENNReal.ofReal_le_ofReal (hb j)))
  rw [ofReal_integral_eq_lintegral_ofReal (hS j) (hS₀ j)]
  exact le_of_eq (lintegral_congr_ae ((hS₀ j).mono fun _ hx ↦ Real.eNorm_eq_ofReal hx))

private theorem energy_estimate {s c d e b : ℝ}
    (hs : 0 ≤ s) (hc : c ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) (he : e ^ 2 ≤ s * b) :
    s ≤ 2 * (s + c ^ 2 * d + 2 * e) + 2 * ‖d‖ + 4 * b := by
  have h : |4 * e| ≤ s + 4 * b := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by linarith only [hs,hb]), sq_abs]
    nlinarith only [he, sq_nonneg (s - 4 * b)]
  have hc' : c ^ 2 ≤ 1 := by nlinarith only [hc.1, hc.2]
  have hd : -(c ^ 2 * d) ≤ ‖d‖ := by
    rw [Real.norm_eq_abs]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hc'
  linarith only [hd, (abs_le.mp h).1]

/-- Local energy estimate from testing the weighted equation with
`χ² v`, where `χ` includes the fixed outer cutoff. In the application
`U = |∇v|²`, `D = v Δ_f v` on the cutoff support and
`B = v² |∇χ|²`. The cutoff energies suffice to recover integrability
on `K` by Fatou's lemma. -/
theorem integrableOn_of_cutoff_energy {K : Set X}
    {U D : X → ℝ} {χ E B : ℕ → X → ℝ} {C : ℝ}
    (hU : ∀ᵐ x ∂μ, 0 ≤ U x) (hD : Integrable D μ)
    (hχ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hC : ∀ j, (∫ x, B j x ∂μ) ≤ C)
    (hbound : ∀ j, ∀ᵐ x ∂μ, E j x ^ 2 ≤ χ j x ^ 2 * U x * B j x)
    (hS : ∀ j, Integrable (fun x ↦ χ j x ^ 2 * U x) μ)
    (htest : ∀ j, let F := fun x ↦ χ j x ^ 2 * U x + χ j x ^ 2 * D x + 2 * E j x
      Integrable F μ ∧ (∫ x, F x ∂μ) = 0) : IntegrableOn U K μ := by
  have hS₀ (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ χ j x ^ 2 * U x :=
    hU.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx
  refine integrableOn_of_energy_limit (C := 2 * (∫ x, ‖D x‖ ∂μ) + 4 * C) hS hS₀ ?_ ?_
  · filter_upwards [hχlim] with x hx
    simpa only [one_pow, one_mul] using (hx.pow 2).mul_const (U x)
  intro j
  obtain ⟨hi, hz⟩ := htest j
  refine (integral_mono_ae (hS j) (((hi.const_mul 2).add (hD.norm.const_mul 2)).add
    ((hB j).const_mul 4)) ?_).trans ?_
  · filter_upwards [hS₀ j, hχ j, hB₀ j, hbound j] with x hs hc hb he
    exact energy_estimate hs hc hb he
  · rw [integral_add' ((hi.const_mul 2).add (hD.norm.const_mul 2)) ((hB j).const_mul 4),
      integral_add' (hi.const_mul 2) (hD.norm.const_mul 2), integral_const_mul, integral_const_mul,
      integral_const_mul, hz, mul_zero, zero_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC j) (by norm_num))

/-- For a product test, bounds on its coefficients control the main term
by an integrable function plus a multiple of the local energy. The same
local energy controls the error from differentiating the cutoff. -/
theorem integrable_and_integral_eq_zero_of_cutoff {K : Set X}
    {H F U : X → ℝ} {χ E B : ℕ → X → ℝ} {c d : ℝ}
    (hK : MeasurableSet K) (hU : IntegrableOn U K μ) (hU₀ : ∀ᵐ x ∂μ, 0 ≤ U x)
    (hH : AEStronglyMeasurable H μ) (hF : Integrable F μ)
    (hmain : ∀ᵐ x ∂μ, ‖H x‖ ≤ F x + c * K.indicator U x)
    (hχ : ∀ j, Measurable (χ j)) (hχ₀ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hBlim : Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0))
    (hE : ∀ j, AEStronglyMeasurable (E j) μ) (hd : 0 ≤ d)
    (hbound : ∀ j, ∀ᵐ x ∂μ, E j x ^ 2 ≤ d * K.indicator U x * B j x)
    (htest : ∀ j, (∫ x, χ j x * H x + E j x ∂μ) = 0) :
    Integrable H μ ∧ (∫ x, H x ∂μ) = 0 := by
  have hI := (integrable_indicator_iff hK).mpr hU
  have hh : Integrable H μ := (hF.add (hI.const_mul c)).mono' hH hmain
  refine ⟨hh, integral_eq_zero_of_cutoff hh hχ hχ₀ hχlim (hI.const_mul d) ?_
    hB hB₀ hBlim hE hbound htest⟩
  filter_upwards [hU₀] with x hx
  refine mul_nonneg hd ?_
  by_cases hxK : x ∈ K
  · rwa [indicator_of_mem hxK]
  · exact (indicator_of_notMem hxK U).ge

end LeanGeometry.Kahler
