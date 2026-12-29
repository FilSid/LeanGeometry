module

public import LeanGeometry.Geometry.Complex.Wirtinger
import LeanGeometry.Geometry.Kahler.LoweredCurvature
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Transport of the antiholomorphic derivative of an endomorphism

A holomorphic map which intertwines two fields of endomorphisms also
intertwines their antiholomorphic derivatives. The derivative of the
complex Jacobian in the antiholomorphic direction vanishes.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The Jacobian need not be invertible for the intertwining identity. -/
theorem wirtingerBar_intertwine {P Q : V → M} {F : V → V} {z : V}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q (F z))
    (hF : ContDiffAt ℂ 2 F z)
    (he : ∀ᶠ x in 𝓝 z, let J := LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap
      J * P x = Q (F x) * J) (v u : V) :
    fderiv ℂ F z (wirtingerBar P z v *ᵥ u) =
      wirtingerBar Q (F z) (fderiv ℂ F z v) *ᵥ fderiv ℂ F z u := by
  let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap
  have hj : DifferentiableAt ℂ J z := by
    have hd := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      differentiableAt_pi.mp (hd.clm_apply (differentiableAt_const (Pi.single j 1))) i
  have hz : wirtingerBar J z v = 0 := by
    erw [wirtingerBar, hj.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • (fderiv ℂ J z v + I • fderiv ℂ J z (I • v)) = _
    rw [map_smul, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
  have hf := hF.differentiableAt two_ne_zero
  have hc : wirtingerBar (Q ∘ F) z v = wirtingerBar Q (F z) (fderiv ℂ F z v) := by
    erw [wirtingerBar, wirtingerBar, fderiv_comp z hQ (hf.restrictScalars ℝ),
      hf.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • (fderiv ℝ Q (F z) (fderiv ℂ F z v) +
      I • fderiv ℝ Q (F z) (fderiv ℂ F z (I • v))) = _
    rw [map_smul]
    rfl
  have h : (fun x ↦ J x * P x) =ᶠ[𝓝 z] fun x ↦ (Q ∘ F) x * J x := he
  have hd := wirtingerBar_congr h v
  rw [wirtingerBar_matrix_mul (hj.restrictScalars ℝ) hP,
    wirtingerBar_matrix_mul (hQ.comp z (hf.restrictScalars ℝ)) (hj.restrictScalars ℝ),
    hz, hc, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at hd
  have hjv (s : V) : J z *ᵥ s = fderiv ℂ F z s := LinearMap.toMatrix'_mulVec _ s
  rw [← hjv, ← hjv u, mulVec_mulVec, hd, ← mulVec_mulVec]

end LeanGeometry.Kahler
