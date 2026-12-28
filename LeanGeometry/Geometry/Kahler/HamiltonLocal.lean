module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-!
# A local Hamilton identity with holomorphic correction

For a holomorphic vector field A, the imaginary part of a holomorphic
function J can cancel the derivative of a potential along iA. The real
part then corrects the derivative along A with the same coefficient.
This allows the log determinant to be used in arbitrary charts.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- Differentiating a rotated potential identity with a holomorphic
correction. The factor two comes from the normalization of dᶜ. -/
theorem hasFDerivAt_zero_iff_of_rotated_identity {p q : V → ℝ} {A : V → V} {J : V → ℂ} {z : V}
    (hp : ContDiffAt ℝ 2 p z) (hq : DifferentiableAt ℝ q z)
    (ha : DifferentiableAt ℂ A z) (hj : DifferentiableAt ℂ J z)
    (hi : ∀ᶠ y in 𝓝 z, fderiv ℝ p y (I • A y) = 2 * (J y).im) :
    HasFDerivAt (fun y ↦ fderiv ℝ p y (A y) + 2 * (J y).re - 2 * q y)
      (0 : V →L[ℝ] ℝ) z ↔ ∀ v, localDDC p z ![A z, I • v] = fderiv ℝ q z v := by
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hA := ha.hasFDerivAt.restrictScalars ℝ
  have hJ := hj.hasFDerivAt.restrictScalars ℝ
  have hI := hd.clm_apply (hA.const_smul I)
  have hIm := (imCLM.hasFDerivAt.comp z hJ).const_smul (2 : ℝ)
  have hRe := (reCLM.hasFDerivAt.comp z hJ).const_smul (2 : ℝ)
  have hh := ((hd.clm_apply hA).add hRe).sub (hq.hasFDerivAt.const_smul (2 : ℝ))
  have hcalc (v : V) : fderiv ℝ p z (fderiv ℂ A z v) + fderiv ℝ (fderiv ℝ p) z v (A z)
      + 2 * (fderiv ℂ J z v).re = 2 * localDDC p z ![A z, I • v] := by
    have h := DFunLike.congr_fun (hI.unique (hIm.congr_of_eventuallyEq hi)) (I • v)
    change fderiv ℝ p z (I • fderiv ℂ A z (I • v)) +
      fderiv ℝ (fderiv ℝ p) z (I • v) (I • A z) = 2 * (fderiv ℂ J z (I • v)).im at h
    rw [map_smul (fderiv ℂ A z) I v, smul_smul, I_mul_I, neg_one_smul, map_neg,
      map_smul (fderiv ℂ J z) I v, smul_eq_mul, I_mul_im] at h
    rw [localDDC, extDeriv_dC_eq hp]
    simp only [leviValue, smul_smul, I_mul_I, neg_one_smul, map_neg]
    have hs := hp.isSymmSndFDerivAt (by simp)
    rw [hs.eq (I • A z) (I • v), hs.eq (A z) v]
    linarith only [h]
  constructor
  · intro hzero v
    have h := DFunLike.congr_fun (hh.unique hzero) v
    change fderiv ℝ p z (fderiv ℂ A z v) + fderiv ℝ (fderiv ℝ p) z v (A z)
      + 2 * (fderiv ℂ J z v).re - 2 * fderiv ℝ q z v = 0 at h
    rw [hcalc v] at h
    linarith only [h]
  · intro hb
    apply hh.congr_fderiv
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change fderiv ℝ p z (fderiv ℂ A z v) + fderiv ℝ (fderiv ℝ p) z v (A z)
      + 2 * (fderiv ℂ J z v).re - 2 * fderiv ℝ q z v = 0
    rw [hcalc v, hb v, sub_self]

/-- The forward construction of the corrected Hamilton quantity. -/
theorem hasFDerivAt_zero_of_rotated_identity {p q : V → ℝ} {A : V → V} {J : V → ℂ} {z : V}
    (hp : ContDiffAt ℝ 2 p z) (hq : DifferentiableAt ℝ q z)
    (ha : DifferentiableAt ℂ A z) (hj : DifferentiableAt ℂ J z)
    (hi : ∀ᶠ y in 𝓝 z, fderiv ℝ p y (I • A y) = 2 * (J y).im)
    (hb : ∀ v, localDDC p z ![A z, I • v] = fderiv ℝ q z v) :
    HasFDerivAt (fun y ↦ fderiv ℝ p y (A y) + 2 * (J y).re - 2 * q y)
      (0 : V →L[ℝ] ℝ) z :=
  (hasFDerivAt_zero_iff_of_rotated_identity hp hq ha hj hi).mpr hb

end LeanGeometry.Kahler
