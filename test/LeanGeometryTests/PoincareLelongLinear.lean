module

import LeanGeometry.Bridges.Kahler.PoincareLelongLinear
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.Complex.Determinant
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped ContDiff

section

variable {m : ℕ} {φ : (Fin (m + 1) → ℂ) → ℝ}
variable (e : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ))
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)

example : LocallyIntegrable (fun z : W ↦ Real.log (normSq (e z 0))) :=
  locallyIntegrable_log_normSq_linearCoord e

example (hφ : Continuous φ) (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable (fun y : V ↦ φ (e.symm (Fin.cons a y))) :=
  integrable_linearCoord_slice e hφ hc a

variable (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : Fin (m + 1) → ℂ)
include hφ hc

example : Integrable (fun z : W ↦ Real.log (normSq (e z 0)) * localDDC φ z ![u,v]) :=
  integrable_log_normSq_linearCoord_mul_localDDC e hφ hc u v

example :
    (∫ z : W, Real.log (normSq (e z 0)) * localDDC φ z ![u,v]) =
      |(LinearMap.det (e.restrictScalars ℝ : W →ₗ[ℝ] W))⁻¹| *
        ((star (e u 0) * e v 0).im *
          (2 * Real.pi * ∫ y : V, φ (e.symm (Fin.cons (0 : ℂ) y)))) :=
  integral_log_normSq_linearCoord_mul_localDDC e hφ hc u v

example {c : ℂ} (hc₀ : c ≠ 0) :
    (∫ z : W, Real.log (normSq (c * e z 0)) * localDDC φ z ![u,v]) =
      ∫ z : W, Real.log (normSq (e z 0)) * localDDC φ z ![u,v] :=
  integral_log_normSq_mul_linearCoord_mul_localDDC e hc₀ hφ hc u v

-- Even the two parametrized slice formulas agree for equal kernels.
example (f : W ≃L[ℂ] W) (hker : ∀ z : W, e z 0 = 0 ↔ f z 0 = 0) :
    |(LinearMap.det (e.restrictScalars ℝ : W →ₗ[ℝ] W))⁻¹| *
        ((star (e u 0) * e v 0).im *
          (2 * Real.pi * ∫ y : V, φ (e.symm (Fin.cons (0 : ℂ) y)))) =
      |(LinearMap.det (f.restrictScalars ℝ : W →ₗ[ℝ] W))⁻¹| *
        ((star (f u 0) * f v 0).im *
          (2 * Real.pi * ∫ y : V, φ (f.symm (Fin.cons (0 : ℂ) y)))) := by
  rw [← integral_log_normSq_linearCoord_mul_localDDC e hφ hc,
    ← integral_log_normSq_linearCoord_mul_localDDC f hφ hc]
  exact integral_log_normSq_linearCoord_mul_localDDC_congr e f hker hφ hc u v

end

-- The chart (2z₀ + z₁, z₁) has real determinant four. Its zero slice
-- parametrizes the non-coordinate complex line z₀ = −z₁/2.
example {φ : (Fin 2 → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (u v : Fin 2 → ℂ) :
    (∫ z : Fin 2 → ℂ, Real.log (normSq (2 * z 0 + z 1)) * localDDC φ z ![u,v]) =
      (4 : ℝ)⁻¹ * ((star (2 * u 0 + u 1) * (2 * v 0 + v 1)).im *
        (2 * Real.pi * ∫ y : Fin 1 → ℂ, φ ![-y 0 / 2, y 0])) := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) + (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
  let w : Fin 2 → ℂ := ![1, 0]
  have hw : f w = 1 := by simp [f, w]
  have hu : IsUnit (1 + f w) := by rw [hw, isUnit_iff_ne_zero]; norm_num
  let e := (LinearEquiv.dilatransvection hu).toContinuousLinearEquiv
  have hd : LinearMap.det (e.restrictScalars ℝ : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ)) = 4 := by
    change LinearMap.det ((LinearMap.transvection f w).restrictScalars ℝ) = 4
    rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.transvection.det, hw]
    norm_num [Complex.normSq_apply]
  have he (z : Fin 2 → ℂ) : e z 0 = 2 * z 0 + z 1 := by
    change (z + f z • w) 0 = _
    simp [f, w]
    ring
  have hs (y : Fin 1 → ℂ) : e.symm (Fin.cons (0 : ℂ) y) = ![-y 0 / 2, y 0] := by
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    fin_cases i
    · change 0 = e ![-y 0 / 2, y 0] 0
      rw [he]
      simp
      ring
    · change y 0 = (![-y 0 / 2, y 0] + f ![-y 0 / 2, y 0] • w) 1
      simp [w]
  have h := integral_log_normSq_linearCoord_mul_localDDC (m := 1) e hφ hc u v
  simp only [hd, he, hs, abs_of_pos (by norm_num : 0 < (4 : ℝ)⁻¹)] at h
  exact h

assert_no_sorry LeanGeometry.Kahler.locallyIntegrable_log_normSq_linearCoord
assert_no_sorry LeanGeometry.Kahler.integrable_log_normSq_linearCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integrable_linearCoord_slice
assert_no_sorry LeanGeometry.Kahler.integral_log_normSq_linearCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integral_log_normSq_mul_linearCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integral_log_normSq_linearCoord_mul_localDDC_congr
