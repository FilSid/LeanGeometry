module

public import LeanGeometry.Ilmanen1995.GaussianVagueLimit
public import LeanGeometry.Ilmanen1995.ParabolicShrinkerDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial Gaussian integration and parabolic centers -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The spatial Gaussian mass of an immersion is its material
Gaussian integral, counting all sheets. -/
public theorem surfaceGaussianMass_map {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {F : M → E} (hF : Measurable F) (y : E) {s t : ℝ} (ht : t < s) :
    surfaceGaussianMass (μ.map F) y s t =
      (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 s (F x-y) t) ∂μ).toReal := by
  have hc : Continuous (fun x ↦ backwardGaussian 2 s (x-y) t) := by
    unfold backwardGaussian
    fun_prop
  rw [surfaceGaussianMass,integral_map hF.aemeasurable hc.aestronglyMeasurable]
  exact integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ (backwardGaussian_pos _ ht _).le)
    (hc.measurable.comp hF).aestronglyMeasurable

variable [NormedSpace ℝ E]

/-- Move both the integration measure and the Gaussian pole through
a parabolic dilation. The factors cancel exactly in dimension two. -/
public theorem surfaceGaussianMass_parabolicAreaRescale
    (μ : Measure E) (y z : E) (T : ℝ) {k s t : ℝ} (hk : 0 < k) (ht : t < s) :
    surfaceGaussianMass (parabolicAreaRescale y k μ) z s t =
      surfaceGaussianMass μ (y+k • z) (T+k^2*s) (T+k^2*t) := by
  have he (x : E) : backwardGaussian 2 s (k⁻¹ • (x-y) - z) t =
      k^2 * backwardGaussian 2 (T+k^2*s) (x-(y+k • z)) (T+k^2*t) := by
    have h := backwardGaussian_two_parabolic_time (T+k^2*s) hk (t-s)
      (sub_neg.mpr ht) (x-(y+k • z))
    rw [show T+k^2*s+k^2*(t-s) = T+k^2*t by ring,← sub_sub,smul_sub,inv_smul_smul₀ hk.ne'] at h
    simpa only [backwardGaussian,zero_sub,neg_sub,← sub_sub x y (k • z)] using h
  have hm : Measurable (fun x : E ↦ k⁻¹ • (x-y)) := by fun_prop
  have hc : Continuous (fun x ↦ backwardGaussian 2 s (x-z) t) := by
    unfold backwardGaussian
    fun_prop
  unfold surfaceGaussianMass parabolicAreaRescale
  rw [integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp_rw [he]
  rw [integral_const_mul,smul_eq_mul,← mul_assoc,← mul_pow,inv_mul_cancel₀ hk.ne',
    one_pow,one_mul]

end LeanGeometry.Ilmanen1995
