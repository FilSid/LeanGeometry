module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Squared cutoff estimates with an explicit derivative hypothesis -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-- Completing the square in the localized first variation for the nonnegative
cutoff `φ = ψ ^ 2` bounds the integrand by the squared gradient of `ψ`.
The bound holds at zeros of the cutoff and uses no division. -/
public theorem squaredCutoff_firstVariation_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ : ℝ) (G H : E) :
    -(ψ ^ 2) * ‖H‖ ^ 2 + ⟪(2 * ψ) • G, H⟫_ℝ ≤ ‖G‖ ^ 2 := by
  have h := sq_nonneg ‖ψ • H - G‖
  rw [norm_sub_sq_real, real_inner_smul_left,
    real_inner_comm G H, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  rw [real_inner_smul_left]
  linarith only [h]

/-- If a squared-cutoff observable satisfies the localized first-variation
derivative formula, uniform control of the support mass and squared gradient
gives a one-sided slope bound, including the endpoints of the time interval.
This statement applies to abstract area measures once the indicated
first-variation identity and integrability have been supplied. -/
public theorem upperSlope_squaredCutoff_of_hasDerivAt
    {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace M] [MeasurableSpace E] (μ : ℝ → Measure M) (F H : ℝ → M → E)
    (ψ : E → ℝ) {K : Set E} (hK : MeasurableSet K) (hsupport : Function.support ψ ⊆ K)
    {A B : ℝ≥0} (hgrad : ∀ x ∈ K, ‖gradient ψ x‖ ^ 2 ≤ A)
    {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Ioo a b, Measurable (F t))
    (hμ : ∀ t ∈ Ioo a b, μ t ((F t) ⁻¹' K) ≤ (B : ℝ≥0∞))
    (hcont : ContinuousOn (fun t ↦ ∫ p, ψ (F t p) ^ 2 ∂(μ t)) (Icc a b))
    (hInt : ∀ t ∈ Ioo a b, Integrable
      (fun p ↦ -(ψ (F t p) ^ 2) * ‖H t p‖ ^ 2 +
        ⟪(2 * ψ (F t p)) • gradient ψ (F t p), H t p⟫_ℝ) (μ t))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt (fun t ↦ ∫ p, ψ (F t p) ^ 2 ∂(μ t))
      (∫ p, -(ψ (F t p) ^ 2) * ‖H t p‖ ^ 2 +
        ⟪(2 * ψ (F t p)) • gradient ψ (F t p), H t p⟫_ℝ ∂(μ t)) t) :
    (∫ p, ψ (F b p) ^ 2 ∂(μ b)) - (∫ p, ψ (F a p) ^ 2 ∂(μ a)) ≤
      (A : ℝ) * B * (b - a) := by
  let V (t : ℝ) (p : M) := -(ψ (F t p) ^ 2) * ‖H t p‖ ^ 2 +
    ⟪(2 * ψ (F t p)) • gradient ψ (F t p), H t p⟫_ℝ
  let mass (t : ℝ) : ℝ := ∫ p, ψ (F t p) ^ 2 ∂(μ t)
  let L : ℝ := A * (B : ℝ)
  have hderiv_bound (t : ℝ) (ht : t ∈ Ioo a b) : (∫ p, V t p ∂(μ t)) ≤ L := by
    let W := (F t) ⁻¹' K
    have hW : MeasurableSet W := (hF t ht) hK
    have hfinite : μ t W ≠ ⊤ := (lt_of_le_of_lt (hμ t ht) ENNReal.coe_lt_top).ne
    have hI : Integrable (W.indicator (fun _ : M ↦ (A : ℝ))) (μ t) :=
      (integrableOn_const hfinite).integrable_indicator hW
    have hV (p : M) : V t p ≤ W.indicator (fun _ : M ↦ (A : ℝ)) p := by
      by_cases hp : p ∈ W
      · rw [indicator_of_mem hp]
        exact (squaredCutoff_firstVariation_le (ψ (F t p)) (gradient ψ (F t p)) (H t p)).trans
          (hgrad (F t p) hp)
      · have hψ : ψ (F t p) = 0 := notMem_support.mp (fun h ↦ hp (hsupport h))
        simp [V, hψ, indicator_of_notMem hp]
    calc
      _ ≤ ∫ p, W.indicator (fun _ : M ↦ (A : ℝ)) p ∂(μ t) := integral_mono (hInt t ht) hI hV
      _ = (μ t).real W * A := by rw [integral_indicator hW, setIntegral_const, smul_eq_mul]
      _ ≤ L := by
        have hb : (μ t).real W ≤ B := by
          rw [measureReal_def, ← ENNReal.coe_toReal]
          exact ENNReal.toReal_mono ENNReal.coe_ne_top (hμ t ht)
        unfold L
        rw [mul_comm (A : ℝ)]
        exact mul_le_mul_of_nonneg_right hb A.property
  have hmono : AntitoneOn (fun t ↦ mass t - L * t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ (∫ p, V t p ∂(μ t)) - L) (convex_Icc _ _)
      (hcont.sub (continuous_const.mul continuous_id).continuousOn)
    · rw [interior_Icc]
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ L * s) L t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul L
      have hd := (hD t ht).sub hlin
      change HasDerivAt (fun s ↦ mass s - L * s) ((∫ p, V t p ∂(μ t)) - L) t at hd
      exact hd.hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ sub_nonpos.mpr (hderiv_bound t ht)
  have hAB := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  change mass b - mass a ≤ L * (b - a)
  rw [mul_sub]
  linarith only [hAB]

end LeanGeometry.Ilmanen1995
