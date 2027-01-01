module

import LeanGeometry.Bridges.Kahler.LogUnitWeakHessian
import Mathlib.Util.AssertNoSorry

section

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {m : ℕ}
local notation "E" => (Fin (m + 1) → ℂ)

example {A : E → E} {z : E} {h : E → ℂ}
    (hA : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z)
    (hh : AnalyticAt ℂ h z) (hn : h z ≠ 0) :
    let k := fun a ↦ h a * (fderiv ℂ A a).toLinearMap.det
    AnalyticAt ℂ k z ∧ k z ≠ 0 ∧ localDDC (fun a ↦ Real.log (Complex.normSq (k a))) z = 0 :=
  analyticAt_mul_det_fderiv_localDDC hA hh hn

end

assert_no_sorry LeanGeometry.Kahler.analyticAt_mul_det_fderiv_localDDC

section

open LeanGeometry.Kahler MeasureTheory KAWA Complex

variable {m : ℕ}
local notation "E" => (Fin (m + 1) → ℂ)

example {f g : E → ℝ} {k : E → ℂ} {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hk : ∀ z ∈ tsupport φ, AnalyticAt ℂ k z ∧ k z ≠ 0)
    (he : ∀ᵐ a, a ∈ tsupport φ → g a = f a + Real.log (normSq (k a)))
    (v r : E) (hi : Integrable (fun z ↦ f z * localDDC φ z ![v,r])) :
    Integrable (fun z ↦ g z * localDDC φ z ![v,r]) ∧
    (∫ z, g z * localDDC φ z ![v,r]) = ∫ z, f z * localDDC φ z ![v,r] :=
  integral_mul_localDDC_eq_of_ae_log_normSq hφ hc hk he v r hi

assert_no_sorry LeanGeometry.Kahler.integral_log_normSq_mul_localDDC_eq_zero
assert_no_sorry LeanGeometry.Kahler.integral_mul_localDDC_eq_of_ae_log_normSq

end

section

open LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped Topology

variable {m : ℕ}
local notation "E" => (Fin (m + 1) → ℂ)

example {f g u φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hu : ∀ a ∈ tsupport φ, ∃ k : E → ℂ, AnalyticAt ℂ k a ∧ k a ≠ 0 ∧
      u =ᶠ[𝓝 a] fun b ↦ Real.log (normSq (k b)))
    (he : ∀ᵐ a, a ∈ tsupport φ → g a = f a + u a)
    (v r : E) (hi : Integrable (fun z ↦ f z * localDDC φ z ![v,r])) :
    Integrable (fun z ↦ g z * localDDC φ z ![v,r]) ∧
    (∫ z, g z * localDDC φ z ![v,r]) = ∫ z, f z * localDDC φ z ![v,r] :=
  integral_mul_localDDC_eq_of_ae_locally_log_normSq hφ hc hu he v r hi

assert_no_sorry LeanGeometry.Kahler.integral_mul_localDDC_eq_zero_of_locally_log_normSq
assert_no_sorry LeanGeometry.Kahler.integral_mul_localDDC_eq_of_ae_locally_log_normSq

end
