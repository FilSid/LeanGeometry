/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Analysis.PDE.Gradient
public import LeanGeometry.Bridges.PDE.Euclidean
import Mathlib.Tactic.Linarith

/-!
# Fréchet derivatives and coordinate gradients

The coordinate dot product represents a linear functional exactly. Its Euclidean
bound uses the length of the coordinate gradient. A bound on the operator norm
for the product norm instead controls each component and yields a factor of
`d` for the squared length. The original Gaussian helper names are retained.
-/

@[expose] public section

namespace PDE

theorem ContinuousLinearMap.apply_eq_vecDot_basisValues
    {d : ℕ} (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = vecDot (fun i => L (basisVec i)) v := by
  have h := congrArg L (sum_smul_basisVec v)
  simpa [vecDot, mul_comm] using h.symm

theorem fderiv_apply_eq_vecDot_classicalGradient {d : ℕ} (f : Vec d → ℝ) (x v : Vec d) :
    (fderiv ℝ f x) v = vecDot (classicalGradient f x) v :=
  ContinuousLinearMap.apply_eq_vecDot_basisValues (fderiv ℝ f x) v

theorem abs_fderiv_apply_le_vecEuclideanNorm_gradient_mul {d : ℕ}
    (f : Vec d → ℝ) (x v : Vec d) :
    |(fderiv ℝ f x) v| ≤ vecEuclideanNorm (classicalGradient f x) * vecEuclideanNorm v := by
  rw [fderiv_apply_eq_vecDot_classicalGradient]
  exact abs_vecDot_le_vecEuclideanNorm_mul (classicalGradient f x) v

namespace GaussianPoincare

variable {d : ℕ}

-- Keep the coordinate bounds independent of the original rotation argument.
theorem norm_basisVec_le (i : Fin d) : ‖(basisVec i : Vec d)‖ ≤ 1 :=
  (norm_le_vecEuclideanNorm _).trans (vecEuclideanNorm_basisVec i).le

theorem abs_classicalGradient_le {u : Vec d → ℝ} {L : ℝ} (hL : ∀ x, ‖fderiv ℝ u x‖ ≤ L)
    (x : Vec d) (i : Fin d) : |classicalGradient u x i| ≤ L := by
  have h := (fderiv ℝ u x).le_opNorm (basisVec i)
  rw [Real.norm_eq_abs] at h
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_le i)).trans (hL x))

theorem bound_vecNormSq_gradient {u : Vec d → ℝ} {L : ℝ} (hL : ∀ x, ‖fderiv ℝ u x‖ ≤ L)
    (x : Vec d) : vecNormSq (classicalGradient u x) ≤ d * L ^ 2 := by
  have h : ‖classicalGradient u x‖ ≤ L :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hL x))).mpr fun i =>
      (Real.norm_eq_abs _).le.trans (abs_classicalGradient_le hL x i)
  exact (vecNormSq_le_natCast_mul_norm_sq _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (Nat.cast_nonneg d))

theorem norm_le_one_add_vecNormSq (x : Vec d) : ‖x‖ ≤ 1 + vecNormSq x := by
  apply (norm_le_vecEuclideanNorm _).trans
  nlinarith [sq_nonneg (vecEuclideanNorm x - 1/2), vecEuclideanNorm_sq x]

end GaussianPoincare
end PDE
