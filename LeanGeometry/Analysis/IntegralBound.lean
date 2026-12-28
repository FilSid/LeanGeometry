module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Integrability of a limit with a one-sided bound

Subtract an integrable lower bound before applying Fatou. This
allows the functions to have arbitrarily large positive peaks.
-/

public section
namespace LeanGeometry

open Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An almost everywhere limit inherits an integral upper bound when
there is a common integrable minorant. In particular the limit is
integrable even if there is no integrable majorant. -/
theorem integrable_of_tendsto_of_integral_le {f : ℕ → X → ℝ} {g u : X → ℝ} {C : ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hle : ∀ j, g ≤ᵐ[μ] f j) (hb : ∀ j, ∫ x, f j x ∂μ ≤ C)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun j ↦ f j x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ ∫ x, u x ∂μ ≤ C := by
  have hx : g ≤ᵐ[μ] u := by
    filter_upwards [ae_all_iff.mpr hle,hu] with x h h'
    exact ge_of_tendsto h' (Eventually.of_forall h)
  have h₀ : 0 ≤ᵐ[μ] u - g := hx.mono fun x h ↦ sub_nonneg.mpr h
  have h₁ : (∫⁻ x, ENNReal.ofReal ((u - g) x) ∂μ) ≤ ENNReal.ofReal (C - ∫ x, g x ∂μ) := by
    have he : (∫⁻ x, ENNReal.ofReal ((u - g) x) ∂μ) =
        ∫⁻ x, liminf (fun j ↦ ENNReal.ofReal ((f j - g) x)) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hu] with x h
      exact (ENNReal.tendsto_ofReal (h.sub_const (g x))).liminf_eq.symm
    rw [he]
    refine (lintegral_liminf_le' (fun j ↦ ((hf j).sub hg).1.aemeasurable.ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (.of_forall fun j ↦ ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf j).sub hg)
      ((hle j).mono fun _ h ↦ sub_nonneg.mpr h),integral_sub' (hf j) hg]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (hb j) le_rfl)
  have hi : Integrable (u - g) μ :=
    ⟨(aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ (hf j).1) hu).sub hg.1,
      (hasFiniteIntegral_iff_ofReal h₀).mpr (h₁.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi' : Integrable u μ := by simpa only [sub_add_cancel] using hi.add hg
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀,integral_sub' hi' hg] at h₁
  have hC := (integral_mono_ae hg (hf 0) (hle 0)).trans (hb 0)
  have h := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hC)).mp h₁
  exact ⟨hi',by linarith only [h]⟩

end LeanGeometry
