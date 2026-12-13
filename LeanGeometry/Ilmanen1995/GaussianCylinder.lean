module

public import LeanGeometry.Ilmanen1995.GaussianExhaustion
public import LeanGeometry.Ilmanen1995.GaussianTimeIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From normalized Gaussian cutoffs to the cylinder inputs of (11) -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

/-- Integrate the localized differential inequality in real time and convert
it to the measure inequality with a nonnegative slice mass and defect. -/
public theorem lintegral_mass_add_dissipation_le_of_hasDerivAt
    {P : Type*} [MeasurableSpace P] (μ : Kernel ℝ P) [IsSFiniteKernel μ]
    {a b : ℝ} (hab : a ≤ b) (m w : ℝ → P → ℝ) (hm : ∀ s ∈ Icc a b, Integrable (m s) (μ s))
    (hw : ∀ s ∈ Icc a b, Integrable (w s) (μ s))
    (hm₀ : ∀ s ∈ Icc a b, ∀ p, 0 ≤ m s p) (hw₀ : ∀ s ∈ Icc a b, ∀ p, 0 ≤ w s p)
    (M' : ℝ → ℝ) :
    let M (s : ℝ) := ∫ p, m s p ∂(μ s)
    let W (s : ℝ) := ∫ p, w s p ∂(μ s)
    ContinuousOn M (Icc a b) → ContinuousOn W (Icc a b) →
    (∀ s ∈ Ioo a b, HasDerivAt M (M' s) s) → (∀ s ∈ Ioo a b, M' s + W s ≤ 0) →
    (∫⁻ p, ENNReal.ofReal (m b p) ∂(μ b)) +
      (∫⁻ s in Ioc a b, ∫⁻ p, ENNReal.ofReal (w s p) ∂(μ s)) ≤
      ∫⁻ p, ENNReal.ofReal (m a p) ∂(μ a) := by
  intro M W hM hW hM' hLoss
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hNonneg (s : ℝ) (hs : s ∈ Ioc a b) : 0 ≤ W s :=
    integral_nonneg (hw₀ s (Ioc_subset_Icc_self hs))
  have hWRep : (∫⁻ s in Ioc a b, ∫⁻ p, ENNReal.ofReal (w s p) ∂(μ s)) =
      ENNReal.ofReal (∫ s in a..b, W s) := by
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal ((hW.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioc).mono hNonneg)]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact (ofReal_integral_eq_lintegral_ofReal (hw s (Ioc_subset_Icc_self hs))
      (ae_of_all _ (hw₀ s (Ioc_subset_Icc_self hs)))).symm
  rw [← ofReal_integral_eq_lintegral_ofReal (hm b hb) (ae_of_all _ (hm₀ b hb)),
    ← ofReal_integral_eq_lintegral_ofReal (hm a ha) (ae_of_all _ (hm₀ a ha)),
    hWRep, ← ENNReal.ofReal_add (integral_nonneg (hm₀ b hb))
      (intervalIntegral.integral_nonneg hab (fun s hs ↦ integral_nonneg (hw₀ s hs)))]
  exact ENNReal.ofReal_le_ofReal (mass_add_intervalIntegral_le_of_hasDerivAt
    hab hM hW hM' hLoss)

/-- All terminal Gaussian mass bounds and the finite defect on the cylinder's
time window follow from the integrated localized cutoff inequality and the
initial open-ball ratios. The defect slice integrability is almost everywhere,
as supplied by Tonelli. The Gaussian pole for the defect is `t+r²`. -/
public theorem gaussian_cylinder_inputs_of_localized_cutoffs
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Kernel ℝ P) [IsSFiniteKernel μ]
    (X H N : ℝ × P → E) (hX : Measurable X) (hH : Measurable H) (hN : Measurable N)
    (y : E) {r t D : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, μ 0 {p | ‖X (0, p) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    let Φ (τ s : ℝ) (p : P) := ENNReal.ofReal (Huisken1990.backwardGaussian 2 τ (X (s, p) - y) s)
    let W (τ s : ℝ) (p : P) := gaussianDefectIntegrand τ s (X (s, p) - y) (H (s, p)) (N (s, p))
    let d (s : ℝ) (p : P) := ‖X (s, p) - y‖ ^ 2 + 4 * s
    (∀ u ∈ Icc (0 : ℝ) t, ∀ τ > u, ∀ j,
      (∫⁻ p, Φ τ u p * expandingParabolicCutoff j (d u p) ∂(μ u)) +
        (∫⁻ s in Ioc 0 u, ∫⁻ p, ENNReal.ofReal (W τ s p) * expandingParabolicCutoff j (d s p) ∂(μ s)) ≤
      ∫⁻ p, Φ τ 0 p * expandingParabolicCutoff j (d 0 p) ∂(μ 0)) →
    (∀ s ∈ Icc (t - r ^ 2) t, ∀ q > 0, (∫⁻ p, Φ (s + q ^ 2) s p ∂(μ s)) ≤ ENNReal.ofReal D) ∧
      (∀ᵐ s ∂(volume.restrict (Icc (t - r ^ 2) t)), Integrable (W (t + r ^ 2) s) (μ s)) ∧
      IntervalIntegrable (fun s ↦ ∫ p, W (t + r ^ 2) s p ∂(μ s)) volume (t - r ^ 2) t ∧
      (∫ s in (t - r ^ 2)..t, ∫ p, W (t + r ^ 2) s p ∂(μ s)) ≤ D := by
  intro Φ W d hCut
  have hMono (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) (τ : ℝ) (hτ : u < τ) :
      (∫⁻ p, Φ τ u p ∂(μ u)) + (∫⁻ s in Ioc 0 u, ∫⁻ p, ENNReal.ofReal (W τ s p) ∂(μ s)) ≤
        ENNReal.ofReal D :=
    gaussian_mass_add_dissipation_le_of_cutoff_and_initial_ratio
      μ X H N hX hH hN y hu.1 hτ hD hInitial (hCut u hu τ hτ)
  have ht : 0 ≤ t := le_trans hTime (sub_le_self t (sq_nonneg r))
  have hPole : t < t + r ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hr)
  have hWMeas : Measurable (Function.uncurry (W (t + r ^ 2))) := by
    change Measurable (fun z : ℝ × P ↦ Huisken1990.backwardGaussian 2 (t + r ^ 2) (X z - y) z.1 *
      ‖H z + (2 * (t + r ^ 2 - z.1))⁻¹ • N z‖ ^ 2)
    exact (measurable_backwardGaussian_two _ (hX.sub_const y)).mul (by fun_prop)
  have hWNonneg (s : ℝ) (hs : s ∈ Ioc (t - r ^ 2) t) (p : P) :
      0 ≤ W (t + r ^ 2) s p :=
    mul_nonneg (Huisken1990.backwardGaussian_pos _ (hs.2.trans_lt hPole) _).le (sq_nonneg _)
  refine ⟨?_, intervalIntegrable_and_integral_le_of_lintegral_compProd μ
    (sub_le_self t (sq_nonneg r)) hD _ hWMeas hWNonneg ?_⟩
  · intro s hs q hq
    exact le_self_add.trans (hMono s ⟨hTime.trans hs.1, hs.2⟩ _
      (lt_add_of_pos_right _ (sq_pos_of_pos hq)))
  · refine (lintegral_mono_set (Ioc_subset_Ioc_left hTime)).trans ?_
    exact le_add_self.trans (hMono t ⟨ht, le_rfl⟩ _ hPole)

end LeanGeometry.Ilmanen1995
