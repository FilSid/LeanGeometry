module

import LeanGeometry.Bridges.Kahler.PoincareLelongCoordinate
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory KAWA Complex InnerProductSpace Laplacian
open scoped ContDiff Distributions

variable {m : ℕ} {g : ℂ → ℝ} {φ : (Fin (m + 1) → ℂ) → ℝ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)

example (hg : LocallyIntegrable g) : LocallyIntegrable (fun z : W ↦ g (z 0)) :=
  locallyIntegrable_firstCoord m hg

example : LocallyIntegrable (fun z : W ↦ Real.log (normSq (z 0))) :=
  locallyIntegrable_log_normSq_firstCoord m

example (hφ : Continuous φ) (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable (fun y : V ↦ φ (Fin.cons a y)) :=
  integrable_firstCoord_slice hφ hc a

section Coefficients

variable (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
include hφ hc

example (hg : LocallyIntegrable g) (u v : W) (hu : u 0 = 0) :
    (∫ z : W, g (z 0) * fderiv ℝ (fderiv ℝ φ) z u v) = 0 :=
  integral_firstCoord_mul_hessian_eq_zero hg hφ hc u v hu

example {f : W → ℝ} (hf : LocallyIntegrable f) (u v : W) :
    Integrable (fun z : W ↦ f z * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC hf hφ hc u v

example (hg : LocallyIntegrable g) (u v : W) :
    Integrable (fun z : W ↦ g (z 0) * localDDC φ z ![u,v]) :=
  integrable_firstCoord_mul_localDDC hg hφ hc u v

example (hg : LocallyIntegrable g) (u v : W) :
    (∫ z : W, g (z 0) * localDDC φ z ![u,v]) =
      (star (u 0) * v 0).im * ∫ y : V, ∫ b : ℂ,
        g b * ((1 / 2 : ℝ) * Δ (fun z : ℂ ↦ φ (Fin.cons z y)) b) :=
  integral_firstCoord_mul_localDDC hg hφ hc u v

example (u v : W) :
    Integrable (fun z : W ↦ Real.log (normSq (z 0)) * localDDC φ z ![u,v]) :=
  integrable_log_normSq_firstCoord_mul_localDDC hφ hc u v

example (u v : W) :
    (∫ z : W, Real.log (normSq (z 0)) * localDDC φ z ![u,v]) =
      (star (u 0) * v 0).im * (2 * Real.pi * ∫ y : V, φ (Fin.cons (0 : ℂ) y)) :=
  integral_log_normSq_firstCoord_mul_localDDC hφ hc u v

example (u v : W) (ht : u 0 = 0 ∨ v 0 = 0) :
    (∫ z : W, Real.log (normSq (z 0)) * localDDC φ z ![u,v]) = 0 := by
  rw [integral_log_normSq_firstCoord_mul_localDDC hφ hc]
  rcases ht with h | h <;> simp [h]

end Coefficients

-- Adding the branch potential (1 − 1/r) log |z₀|² to a locally integrable
-- density produces the stated contribution on every chart test function.
example {Ω : TopologicalSpace.Opens (Fin (m + 1) → ℂ)} (ψ : 𝓓(Ω, ℝ))
    (r : ℕ) (f : W → ℝ) (hf : LocallyIntegrable f) :
    let e : W := Pi.single 0 1
    let c := 1 - 1 / (r : ℝ)
    (∫ z : W, (f z + c * Real.log (normSq (z 0))) * localDDC ψ z ![e, I • e]) =
      (∫ z : W, f z * localDDC ψ z ![e, I • e]) +
        c * (2 * Real.pi * ∫ y : V, ψ (Fin.cons (0 : ℂ) y)) := by
  intro e c
  have hψ : ContDiff ℝ 2 ψ := ψ.contDiff.of_le (by simp)
  have hlog := integrable_log_normSq_firstCoord_mul_localDDC hψ ψ.hasCompactSupport e (I • e)
  have hbase := integrable_mul_localDDC hf hψ ψ.hasCompactSupport e (I • e)
  simp only [add_mul, mul_assoc]
  rw [integral_add hbase (hlog.const_mul c), integral_const_mul,
    integral_log_normSq_firstCoord_mul_localDDC hψ ψ.hasCompactSupport]
  simp [e, mul_assoc]

assert_no_sorry LeanGeometry.Kahler.locallyIntegrable_firstCoord
assert_no_sorry LeanGeometry.Kahler.integral_firstCoord_mul_hessian_eq_zero
assert_no_sorry LeanGeometry.Kahler.integrable_firstCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integral_firstCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.locallyIntegrable_log_normSq_firstCoord
assert_no_sorry LeanGeometry.Kahler.integrable_log_normSq_firstCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integrable_firstCoord_slice
assert_no_sorry LeanGeometry.Kahler.integral_log_normSq_firstCoord_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integrable_mul_localDDC
