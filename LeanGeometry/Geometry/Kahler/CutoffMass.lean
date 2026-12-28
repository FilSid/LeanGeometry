module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # Local mass from balanced compact tests

The positive part of a signed test may approach the singular set.
If the negative part stays over a compact regular region, zero total
integral for compact truncations bounds the positive mass by Fatou.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common integrable lower bound and zero integrals suffice for
integrability of the almost everywhere limit. -/
theorem integrable_of_zero_integrals {D G : X → ℝ} {S : ℕ → X → ℝ}
    (hG : Integrable G μ) (hS : ∀ j, Integrable (S j) μ)
    (hn : ∀ j, (∫ x, S j x ∂μ) = 0)
    (hb : ∀ j, ∀ᵐ x ∂μ, -G x ≤ S j x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j ↦ S j x) atTop (𝓝 (D x))) : Integrable D μ := by
  have hm (j : ℕ) := (hS j).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm hl, ?_⟩
  have hle (j : ℕ) : (∫ x, ‖S j x‖ ∂μ) ≤ 2 * ∫ x, ‖G x‖ ∂μ := by
    have ht : (∫ x, ‖S j x‖ ∂μ) ≤ ∫ x, S j x + 2 * ‖G x‖ ∂μ := by
      apply integral_mono_ae (hS j).norm ((hS j).add (hG.norm.const_mul _))
      filter_upwards [hb j] with x hx
      change ‖S j x‖ ≤ S j x + 2 * ‖G x‖
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [le_abs_self (G x),Real.norm_eq_abs (G x), norm_nonneg (G x)]
    rwa [integral_add (hS j) (hG.norm.const_mul _),hn,zero_add,integral_const_mul] at ht
  change (∫⁻ x, ‖D x‖ₑ ∂μ) < ⊤
  have he : (∫⁻ x, ‖D x‖ₑ ∂μ) =
      ∫⁻ x, liminf (fun j ↦ ‖S j x‖ₑ) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hl] with x hx using hx.eNorm.liminf_eq.symm
  rw [he]
  refine lt_of_le_of_lt ((lintegral_liminf_le' (fun j ↦ (hm j).aemeasurable.eNorm)).trans
    (liminf_le_of_frequently_le' (x := ENNReal.ofReal (2 * ∫ x, ‖G x‖ ∂μ))
      (.of_forall fun j ↦ ?_))) ENNReal.ofReal_lt_top
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hle j))
  rw [ofReal_integral_eq_lintegral_ofReal (hS j).norm (ae_of_all _ fun x ↦ norm_nonneg _)]
  simp only [ofReal_norm, le_refl]

/-- A compact set containing all negative values is sufficient. The
cutoff need converge to one only at points carrying a nonzero density. -/
theorem integrable_of_compact_negative_part [TopologicalSpace X] [BorelSpace X] [T2Space X]
    [IsFiniteMeasureOnCompacts μ] {D : X → ℝ} (hD : Continuous D)
    {K : Set X} (hK : IsCompact K) (hp : ∀ x, x ∉ K → 0 ≤ D x)
    (q : ℕ → X → ℝ) (hq : ∀ j x, q j x ∈ Icc (0 : ℝ) 1)
    (hi : ∀ j, Integrable (fun x ↦ q j x * D x) μ)
    (hn : ∀ j, (∫ x, q j x * D x ∂μ) = 0)
    (hl : ∀ᵐ x ∂μ, D x ≠ 0 → Tendsto (fun j ↦ q j x) atTop (𝓝 1)) :
    Integrable D μ := by
  have hG : Integrable (K.indicator (fun x ↦ ‖D x‖)) μ :=
    (hD.norm.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  apply integrable_of_zero_integrals hG hi hn
  · intro j
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hh : |q j x * D x| ≤ ‖D x‖ := by
        rw [abs_mul,abs_of_nonneg (hq j x).1,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hq j x).2
      exact (abs_le.mp hh).1
    rw [indicator_of_notMem hx,neg_zero]
    exact mul_nonneg (hq j x).1 (hp x hx)
  filter_upwards [hl] with x hx
  by_cases hz : D x = 0
  · simp only [hz,mul_zero]
    exact tendsto_const_nhds
  simpa only [one_mul] using (hx hz).mul_const (D x)

end LeanGeometry.Kahler
