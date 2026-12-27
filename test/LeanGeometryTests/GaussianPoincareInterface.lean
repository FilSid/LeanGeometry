module

import LeanGeometry.Imports.PDE
import Mathlib.Util.AssertNoSorry

section Heat

open PDE GaussianPoincare MeasureTheory

-- No zero-mean assumption. A change in the coefficient or the density fails here.
example {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (u : Vec d → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) :
    (∫ x, u x ^ 2 * heat d t x) - (∫ x, u x * heat d t x) ^ 2 ≤
      2 * t * ∫ x, vecEuclideanNorm (classicalGradient u x) ^ 2 * heat d t x :=
  gaussian_poincare_full d hd t ht u hu hc

example {d : ℕ} (t : ℝ) (x : Vec d) :
    heat d t x = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      Real.exp (-(∑ i, x i ^ 2) / (4 * t)) := by
  rw [heat, vecNormSq_eq_sum_sq]

example {d : ℕ} (x : Vec d) :
    heat d (1/2) x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-vecNormSq x / 2) := by
  rw [heat, show 4 * Real.pi * (1/2) = 2 * Real.pi by ring, show (4 : ℝ) * (1/2) = 2 by ring]

-- Recover the standard product Gaussian after dilation, including the Jacobian.
example {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Vec d) :
    Real.sqrt (2 * t) ^ d * heat d t (Real.sqrt (2 * t) • x) = heat d (1/2) x := by
  have ha : 0 < Real.sqrt (2 * t) := by positivity
  have hp : (2 * t) ^ (-(d : ℝ) / 2) = (Real.sqrt (2 * t) ^ d)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [heat, heat, vecNormSq_smul, Real.sq_sqrt (by positivity),
    show 4 * Real.pi * t = 2 * t * (2 * Real.pi) by ring,
    show 4 * Real.pi * (1/2) = 2 * Real.pi by ring, show (4 : ℝ) * (1/2) = 2 by ring,
    Real.mul_rpow (by positivity) (by positivity), hp, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  congr 2
  field_simp
  ring

example : ‖(1 : Vec 2)‖ = 1 ∧ vecNormSq (1 : Vec 2) = 2 ∧
    vecEuclideanNorm (1 : Vec 2) = Real.sqrt 2 := by
  have h : vecNormSq (1 : Vec 2) = 2 := by norm_num [vecNormSq_eq_sum_sq, Fin.sum_univ_two]
  exact ⟨norm_one, h, congrArg Real.sqrt h⟩

example (x : Vec 2) :
    vecEuclideanNorm (classicalGradient (fun y : Vec 2 => y 0 + y 1) x) ^ 2 = 2 := by
  let proj (i : Fin 2) : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L := proj 0 + proj 1
  change vecEuclideanNorm (classicalGradient L x) ^ 2 = 2
  rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _), vecNormSq_eq_sum_sq]
  simp only [classicalGradient, L.fderiv, Fin.sum_univ_two]
  norm_num [L, proj, basisVec, Pi.single_apply]

example {d : ℕ} {t : ℝ} (ht : 0 < t) : ∫ x : Vec d, heat d t x = 1 :=
  integral_heat ht

example {d : ℕ} : ∫ x : Vec d, heat d (1/2) x = 1 := integral_heat (by norm_num)

example {d : ℕ} {f : Vec d → ℝ} (x : Vec d) (i : Fin d) :
    classicalGradient f x i = fderiv ℝ f x (basisVec i) := by simp

example {d : ℕ} (i j : Fin d) : basisVec i j = if j = i then 1 else 0 := by simp


end Heat

-- Check the full retained public API, including declarations used only by external clients.
assert_no_sorry PDE.ContDiff.continuous_classicalGradient
assert_no_sorry PDE.ContinuousLinearMap.apply_eq_vecDot_basisValues
assert_no_sorry PDE.GaussianPoincare.abs_classicalGradient_le
assert_no_sorry PDE.GaussianPoincare.bound_vecNormSq_gradient
assert_no_sorry PDE.GaussianPoincare.contDiff_one_of_top
assert_no_sorry PDE.GaussianPoincare.continuous_classicalGradient_apply
assert_no_sorry PDE.GaussianPoincare.continuous_heat
assert_no_sorry PDE.GaussianPoincare.exists_bounds
assert_no_sorry PDE.GaussianPoincare.exp_neg_mul_vecNormSq_eq_prod
assert_no_sorry PDE.GaussianPoincare.gaussian_poincare_full
assert_no_sorry PDE.GaussianPoincare.heat
assert_no_sorry PDE.GaussianPoincare.heat_eq_mul_exp
assert_no_sorry PDE.GaussianPoincare.heat_nonneg
assert_no_sorry PDE.GaussianPoincare.integrable_exp_neg_mul_vecNormSq
assert_no_sorry PDE.GaussianPoincare.integrable_heat
assert_no_sorry PDE.GaussianPoincare.integral_exp_neg_mul_vecNormSq
assert_no_sorry PDE.GaussianPoincare.integral_heat
assert_no_sorry PDE.GaussianPoincare.norm_basisVec_le
assert_no_sorry PDE.GaussianPoincare.norm_le_one_add_vecNormSq
assert_no_sorry PDE.GaussianPoincare.vecDot_smul_right
assert_no_sorry PDE.GaussianPoincare.vecNormSq_add_smul
assert_no_sorry PDE.Mat
assert_no_sorry PDE.Vec
assert_no_sorry PDE.abs_apply_le_vecEuclideanNorm
assert_no_sorry PDE.abs_fderiv_apply_le_vecEuclideanNorm_gradient_mul
assert_no_sorry PDE.abs_le_add_halves_of_sq_le_mul
assert_no_sorry PDE.abs_mul_mul_vecDot_le_add_halves_mul_sq_vecNormSq
assert_no_sorry PDE.abs_vecDot_le_add_halves_vecNormSq
assert_no_sorry PDE.abs_vecDot_le_vecEuclideanNorm_mul
assert_no_sorry PDE.basisVec
assert_no_sorry PDE.basisVec_apply
assert_no_sorry PDE.classicalGradient
assert_no_sorry PDE.classicalGradient_apply
assert_no_sorry PDE.fderiv_apply_eq_vecDot_classicalGradient
assert_no_sorry PDE.norm_le_vecEuclideanNorm
assert_no_sorry PDE.sq_apply_le_vecNormSq
assert_no_sorry PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq
assert_no_sorry PDE.sum_smul_basisVec
assert_no_sorry PDE.vecDot
assert_no_sorry PDE.vecDot_basisVec_left
assert_no_sorry PDE.vecDot_basisVec_right
assert_no_sorry PDE.vecDot_comm
assert_no_sorry PDE.vecEuclideanNorm
assert_no_sorry PDE.vecEuclideanNorm_add_le
assert_no_sorry PDE.vecEuclideanNorm_basisVec
assert_no_sorry PDE.vecEuclideanNorm_eq_zero_iff
assert_no_sorry PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm
assert_no_sorry PDE.vecEuclideanNorm_le_sum_abs
assert_no_sorry PDE.vecEuclideanNorm_neg
assert_no_sorry PDE.vecEuclideanNorm_nonneg
assert_no_sorry PDE.vecEuclideanNorm_pos_iff
assert_no_sorry PDE.vecEuclideanNorm_smul
assert_no_sorry PDE.vecEuclideanNorm_sq
assert_no_sorry PDE.vecEuclideanNorm_sub_comm
assert_no_sorry PDE.vecNormSq
assert_no_sorry PDE.vecNormSq_add_expand
assert_no_sorry PDE.vecNormSq_add_le
assert_no_sorry PDE.vecNormSq_basisVec
assert_no_sorry PDE.vecNormSq_eq_sum_sq
assert_no_sorry PDE.vecNormSq_eq_zero
assert_no_sorry PDE.vecNormSq_eq_zero_iff
assert_no_sorry PDE.vecNormSq_four_add_le
assert_no_sorry PDE.vecNormSq_le_natCast_mul_norm_sq
assert_no_sorry PDE.vecNormSq_neg
assert_no_sorry PDE.vecNormSq_nonneg
assert_no_sorry PDE.vecNormSq_smul
assert_no_sorry PDE.vecNormSq_sub_comm
assert_no_sorry PDE.vecNormSq_sub_le
assert_no_sorry PDE.vecNormSq_weighted_add_le
