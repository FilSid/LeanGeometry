module

import LeanGeometry.Bridges.Kahler.RadialFiberDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory TopologicalSpace Set Matrix
open scoped Distributions

variable {d : ℕ}
local notation "V" => (Fin d → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

theorem affine_weak_unnormalized_review {B : Opens E} {β : E → Mat} (a : ℝ)
    (hβ : ∀ y ∈ B, (β y).IsHermitian)
    (hw : ∀ v : V, let L := fun y => 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
      (∫ y, weakLevi η (q v) y * (a / 2 * ∑ j, ‖y j‖ ^ 2)) = ∫ y, η y * L y) :
    ∀ᵐ y ∂volume.restrict (B : Set E),
      β y = (a / 2) • (1 : Mat) ∧ 2 ^ d * (β y).det.re = a ^ d := by
  have ht := ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq (a / 2) hβ hw
  filter_upwards [ht] with y hy
  refine ⟨hy, ?_⟩
  rw [hy, det_smul_of_tower, det_one, Fintype.card_fin, Complex.smul_re, Complex.one_re,
    smul_eq_mul, mul_one, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem affine_weak_normalized_review {B : Opens E} {β : E → Mat} {m : E → ℝ}
    {a C : ℝ} (ha : 0 < a) (hβ : ∀ y ∈ B, (β y).IsHermitian)
    (hw : ∀ v : V, let L := fun y => 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
      (∫ y, weakLevi η (q v) y * (a / 2 * (∑ j, ‖y j‖ ^ 2) / a)) = ∫ y, η y * L y)
    (hm : ContinuousOn m B) (hm₀ : ∀ y ∈ B, 0 ≤ m y) (hc : 0 ≤ C)
    (hμ : (volume.restrict (B : Set E)).withDensity
        (fun y => ENNReal.ofReal (2 ^ d * C * (β y).det.re)) =
      (volume.restrict (B : Set E)).withDensity (fun y => ENNReal.ofReal (m y))) :
    (∀ᵐ y ∂volume.restrict (B : Set E), (2 : ℝ) ^ d * (β y).det.re = 1) ∧
      ∀ y ∈ B, m y = C := by
  have h (z : ℝ) : a / 2 * z / a = 1 / 2 * z := by
    rw [div_eq_iff ha.ne']
    ring
  simp only [h] at hw
  exact ⟨ae_two_pow_mul_det_re_eq_one_of_ae_eq_half_smul_one
    (ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq (1 / 2) hβ hw),
    fun _ hy => eqOn_radial_fiber_density hβ hw hm hm₀ hc hμ hy⟩

assert_no_sorry affine_weak_normalized_review
#print axioms affine_weak_unnormalized_review
#print axioms affine_weak_normalized_review
#print axioms LeanGeometry.Kahler.ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq
#print axioms LeanGeometry.Kahler.ae_two_pow_mul_det_re_eq_one_of_ae_eq_half_smul_one
#print axioms LeanGeometry.Kahler.eqOn_radial_fiber_density
