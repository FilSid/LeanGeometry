module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Energy of cutoffs from a logarithmic potential

The integration by parts error H has zero mean, although it depends on
the cutoff index. A constant lower bound on H therefore controls the
mass of H plus that constant. Inside the smaller sublevel the outer
cutoff is constant, so the remaining term tends to zero.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory Set
open scoped Topology

/-- Uniform total energy and vanishing energy on the inner sublevel `K`.
Here `W` is the energy of the product cutoff, `G` is the energy of the
soliton potential and `M` bounds the derivative of the transition function. -/
theorem cutoff_energy_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {K : Set X} (hK : MeasurableSet K)
    {M C : ℝ} (hM : 0 ≤ M) {G : X → ℝ} {H W : ℕ → X → ℝ}
    (hG : Integrable G μ) (hH : ∀ j, Integrable (H j) μ)
    (hz : ∀ j, (∫ x, H j x ∂μ) = 0) (hp : ∀ j x, 0 ≤ H j x + C)
    (hW : ∀ j, Integrable (W j) μ) (hn : ∀ j x, 0 ≤ W j x)
    (htotal : ∀ j x, W j x ≤ 2 * M ^ 2 * G x + 2 * M / (j + 1 : ℝ) * (H j x + C))
    (hinner : ∀ j x, x ∈ K → W j x ≤ M / (j + 1 : ℝ) * (H j x + C)) :
    ∃ D, (∀ j, (∫ x, W j x ∂μ) ≤ D) ∧
      Tendsto (fun j ↦ ∫ x in K, W j x ∂μ) atTop (𝓝 0) := by
  have hI (j : ℕ) : Integrable (fun x ↦ H j x + C) μ := (hH j).add (integrable_const C)
  have hmass (j : ℕ) : (∫ x, H j x + C ∂μ) = ∫ _ : X, C ∂μ := by
    rw [integral_add (hH j) (integrable_const C), hz, zero_add]
  refine ⟨2 * M ^ 2 * (∫ x, G x ∂μ) + 2 * M * (∫ _ : X, C ∂μ), ?_, ?_⟩
  · intro j
    have hdiv : 2 * M / (j + 1 : ℝ) ≤ 2 * M :=
      div_le_self (mul_nonneg zero_le_two hM) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine (integral_mono (hW j)
      ((hG.const_mul (2 * M ^ 2)).add ((hI j).const_mul (2 * M))) ?_).trans_eq ?_
    · intro x
      exact (htotal j x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (hp j x)))
    · rw [integral_add' (hG.const_mul (2 * M ^ 2)) ((hI j).const_mul (2 * M)),
        integral_const_mul, integral_const_mul, hmass]
  · have hlim : Tendsto (fun j : ℕ ↦ M / (j + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hu := hlim.mul_const (∫ _ : X, C ∂μ)
    rw [zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j ↦ integral_nonneg (hn j)) fun j ↦ ?_
    rw [← integral_indicator hK]
    refine (integral_mono ((hW j).indicator hK) ((hI j).const_mul (M / (j + 1 : ℝ))) ?_).trans_eq ?_
    · intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hinner j x hx
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (div_nonneg hM (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (hp j x)
    · rw [integral_const_mul, hmass]

end LeanGeometry.Kahler
