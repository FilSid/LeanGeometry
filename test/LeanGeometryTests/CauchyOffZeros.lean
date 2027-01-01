module

import LeanGeometry.Analysis.CauchyOffZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Metric

example {r : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) r) (ha0 : a ≠ 0) :
    (∮ t in C(0, r), t⁻¹ • ((t - a) / (t - a))) = 2 * Real.pi * Complex.I := by
  have hA (t : ℂ) : AnalyticAt ℂ (fun z ↦ z - a) t := by fun_prop
  have h0 : (0 : ℂ) - a ≠ 0 := sub_ne_zero.mpr ha0.symm
  have hb (t : ℂ) (ht : t ∈ sphere (0 : ℂ) r) : t - a ≠ 0 := by
    rintro he
    rw [sub_eq_zero.mp he] at ht
    exact (mem_ball.mp ha).ne (mem_sphere.mp ht)
  have hf (t : ℂ) (_ : t ∈ closedBall (0 : ℂ) r) (ht : t - a ≠ 0) :
      AnalyticAt ℂ (fun z ↦ (z - a) / (z - a)) t ∧ ‖(t - a) / (t - a)‖ ≤ 1 :=
    ⟨(hA t).fun_div (hA t) ht, by simp [div_self ht]⟩
  simpa only [div_self h0, smul_eq_mul, mul_one] using
    circleIntegral_inv_smul_eq_of_analyticAt_off_zeros
      (h := fun z ↦ z - a) (f := fun z ↦ (z - a) / (z - a)) (M := 1)
      (pos_of_mem_ball ha) (fun t _ ↦ hA t) h0 hb hf

assert_no_sorry circleIntegral_inv_smul_eq_of_analyticAt_off_zeros

end LeanGeometry
