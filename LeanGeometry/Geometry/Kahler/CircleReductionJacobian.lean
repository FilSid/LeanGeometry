module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! # The Jacobian correction in holomorphic flow coordinates

The map from straightened coordinates to the original chart need only
be a holomorphic germ with invertible derivative. Its Jacobian changes
the local potential by a pluriharmonic term. The resulting identity
uses real differentials so it composes directly with a real section.
-/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped ContDiff

variable {n : ℕ}
local notation "W" => (Fin n → ℂ)

/-- Logarithm of the squared modulus of the complex Jacobian determinant. -/
@[expose] noncomputable def logJacobianNormSq (G : W → W) (z : W) : ℝ :=
  Real.log (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det)

variable {G : (Fin n → ℂ) → (Fin n → ℂ)} {P : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}

/-- The complex Jacobian determinant is holomorphic. -/
theorem contDiffAt_det_fderiv (hG : ContDiffAt ℂ ω G z) :
    ContDiffAt ℂ ω (fun p ↦ (LinearMap.toMatrix' (fderiv ℂ G p).toLinearMap).det) z := by
  have hd := hG.fderiv_right (m := ω) (by simp)
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
  exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)

/-- The complex Jacobian matrix is a unit at a regular point. -/
theorem isUnit_toMatrix_fderiv (hi : (fderiv ℂ G z).IsInvertible) :
    IsUnit (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at huv
  exact hi.injective huv

/-- The Jacobian determinant is nonzero at a regular point. -/
theorem det_fderiv_ne_zero (hi : (fderiv ℂ G z).IsInvertible) :
    (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_toMatrix_fderiv hi)).ne_zero

/-- The Jacobian correction is smooth near a regular point. -/
theorem contDiffAt_logJacobianNormSq (hG : ContDiffAt ℂ ω G z)
    (hi : (fderiv ℂ G z).IsInvertible) : ContDiffAt ℝ ∞ (logJacobianNormSq G) z :=
  contDiffAt_log_normSq (contDiffAt_det_fderiv hG) (det_fderiv_ne_zero hi)

/-- The negative log Jacobian term in the potential contributes zero curvature. -/
theorem localDDC_comp_sub_logJacobianNormSq (hG : ContDiffAt ℂ ω G z)
    (hi : (fderiv ℂ G z).IsInvertible) (hP : ContDiffAt ℝ 2 P (G z)) :
    localDDC (P ∘ G - logJacobianNormSq G) z =
      (localDDC P (G z)).compContinuousLinearMap (fderiv ℝ G z) := by
  have hG₂ := hG.of_le (m := 2) (by simp)
  have hL : localDDC (logJacobianNormSq G) z = 0 :=
    extDeriv_dC_log_normSq_zero (contDiffAt_det_fderiv hG) (det_fderiv_ne_zero hi)
  rw [localDDC_sub (hP.comp z (hG₂.restrict_scalars ℝ))
    ((contDiffAt_logJacobianNormSq hG hi).of_le (by simp)), hL, sub_zero,
    (hG₂.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  refine (extDeriv_dC_comp_complex hP hG₂ (v 0) (v 1)).trans ?_
  apply congrArg (localDDC P (G z))
  funext i
  fin_cases i <;> rfl

end LeanGeometry.Kahler
