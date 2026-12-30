module

public import LeanGeometry.Geometry.Kahler.CircleReductionJacobian
import LeanGeometry.Geometry.Kahler.DiracCodifferentialChange
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Differentiating the change of density in a holomorphic flow box

If the constant direction v in the new coordinates is the field η in
the old ones, the Jacobian matrix J satisfies DᵥJ = Dη · J. Jacobi's
formula recovers both real derivatives of the logarithmic volume factor,
including the derivative in the imaginary-time direction.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {G η : (Fin n → ℂ) → Fin n → ℂ} {z v : Fin n → ℂ}

private theorem flow_jacobian_derivative (hG : ContDiffAt ℂ 2 G z)
    (hη : DifferentiableAt ℂ η (G z))
    (he : ∀ᶠ p in 𝓝 z, fderiv ℂ G p v = η (G p)) :
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ G y).toLinearMap
    DifferentiableAt ℂ J z ∧
      fderiv ℂ J z v = LinearMap.toMatrix' (fderiv ℂ η (G z)).toLinearMap * J z := by
  intro J
  let T : (V →L[ℂ] V) →L[ℂ] M :=
    LinearMap.toContinuousLinearMap (LinearMap.toMatrix'.toLinearMap.comp
      (ContinuousLinearMap.coeLM ℂ))
  have hd := (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have ht : HasFDerivAt J (T.comp (fderiv ℂ (fderiv ℂ G) z)) z :=
    T.hasFDerivAt.comp z hd.hasFDerivAt
  have h : (fun p ↦ fderiv ℂ G p v) =ᶠ[𝓝 z] η ∘ G := he
  have hv := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hη (hG.differentiableAt two_ne_zero),
    fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply, ContinuousLinearMap.comp_zero,
    zero_add] at hv
  refine ⟨ht.differentiableAt, ?_⟩
  rw [ht.fderiv]
  change LinearMap.toMatrix' ((fderiv ℂ (fderiv ℂ G) z v).toLinearMap) =
    _ * LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro w
  exact ((hG.isSymmSndFDerivAt (by simp)).eq v w).trans (DFunLike.congr_fun hv w)

/-- Trace correction in the two orbit directions. The right side uses the
matrix of the field in the original coordinates, even at a point where
those coordinates have nonunit volume density. -/
theorem fderiv_logJacobianNormSq_of_flowBox (hG : ContDiffAt ℂ ω G z)
    (hi : (fderiv ℂ G z).IsInvertible) (hη : DifferentiableAt ℂ η (G z))
    (he : ∀ᶠ p in 𝓝 z, fderiv ℂ G p v = η (G p)) :
    let D := LinearMap.toMatrix' (fderiv ℂ η (G z)).toLinearMap
    fderiv ℝ (logJacobianNormSq G) z v = 2 * D.trace.re ∧
    fderiv ℝ (logJacobianNormSq G) z (I • v) = 2 * (I • D).trace.re := by
  intro D
  let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ G y).toLinearMap
  obtain ⟨hd, hdv⟩ := flow_jacobian_derivative (hG.of_le (by simp)) hη he
  have hu : IsUnit (J z) := isUnit_toMatrix_fderiv hi
  have ht := wirtinger_log_normSq_det hd hu v
  change wirtinger (fun p ↦ (logJacobianNormSq G p : ℂ)) z v = ((J z)⁻¹ * fderiv ℂ J z v).trace at ht
  rw [wirtinger_eq_ofReal ((contDiffAt_logJacobianNormSq hG hi).differentiableAt (by simp)),
    show fderiv ℂ J z v = D * J z from hdv, ← Matrix.mul_assoc, trace_mul_cycle,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul] at ht
  rw [smul_eq_mul, ← div_eq_inv_mul, div_eq_iff (by norm_num)] at ht
  rw [trace_smul, smul_eq_mul, I_mul_re]
  constructor
  · simpa [smul_eq_mul, mul_comm] using congrArg Complex.re ht
  · have h := congrArg Complex.im ht
    simp [smul_eq_mul] at h
    linarith only [h]

end LeanGeometry.Kahler
