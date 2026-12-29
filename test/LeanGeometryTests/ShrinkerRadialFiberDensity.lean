module

import LeanGeometry.Bridges.Kahler.RadialFiberDensity
import Mathlib.Util.AssertNoSorry

/-! # Normalization of the density in affine base coordinates -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Set KAWA Matrix
open scoped Distributions

variable {d : ℕ}
local notation "W" => (Fin d → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

example {B : Opens E} {β : E → Mat} (c : ℝ)
    (hβ : ∀ y ∈ B, (β y).IsHermitian)
    (hw : ∀ v : W, let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ y, weakLevi η (q v) y * (c * ∑ j, ‖(euclideanModelEquiv d).symm y j‖ ^ 2)) =
          ∫ y, η y * L y) :
    β =ᵐ[volume.restrict B] fun _ ↦ c • (1 : Mat) :=
  ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq c hβ hw

example {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {β : Y → Mat}
    (hβ : β =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) • (1 : Mat)) :
    ∀ᵐ y ∂μ, (2 : ℝ) ^ d * (β y).det.re = 1 :=
  ae_two_pow_mul_det_re_eq_one_of_ae_eq_half_smul_one hβ

example {B : Opens E} {β : E → Mat} {m : E → ℝ} {V_F : ℝ}
    (hβ : ∀ y ∈ B, (β y).IsHermitian)
    (hw : ∀ v : W, let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ y, weakLevi η (q v) y * ((1 / 2 : ℝ) * ∑ j, ‖(euclideanModelEquiv d).symm y j‖ ^ 2)) =
          ∫ y, η y * L y)
    (hm : ContinuousOn m B) (hm₀ : ∀ y ∈ B, 0 ≤ m y) (hV : 0 ≤ V_F)
    (hμ : (volume.restrict (B : Set E)).withDensity
        (fun y ↦ ENNReal.ofReal (2 ^ d * V_F * (β y).det.re)) =
      (volume.restrict (B : Set E)).withDensity (fun y ↦ ENNReal.ofReal (m y))) :
    Set.EqOn m (fun _ ↦ V_F) B :=
  eqOn_radial_fiber_density hβ hw hm hm₀ hV hμ

assert_no_sorry LeanGeometry.Kahler.ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq
assert_no_sorry LeanGeometry.Kahler.ae_two_pow_mul_det_re_eq_one_of_ae_eq_half_smul_one
assert_no_sorry LeanGeometry.Kahler.eqOn_radial_fiber_density
