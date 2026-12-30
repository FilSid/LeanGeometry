module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Tactic.FieldSimp

/-! # Poincaré–Lelong on the complex plane

With `ddC` evaluated on `(1, i)` as one half of the real Laplacian, the logarithm
of the squared norm of a linear function with a simple zero has mass `2π` at that
zero. The logarithm is locally integrable. The integral identity therefore makes
no regularity assumption at the pole of the logarithm.
-/

public section
namespace LeanGeometry

open InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff

/-- The real Laplacian in the orthonormal basis `1, i` of the complex plane. -/
theorem laplacian_complex_plane_apply (φ : ℂ → ℝ) (z : ℂ) :
    Δ φ z = fderiv ℝ (fderiv ℝ φ) z 1 1 + fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem log_normSq (z : ℂ) :
    Real.log (Complex.normSq z) = 2 * Real.log ‖z‖ := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  norm_num

/-- The logarithmic singularity along the normal complex coordinate is locally integrable. -/
theorem locallyIntegrable_log_normSq :
    LocallyIntegrable (fun z : ℂ ↦ Real.log (Complex.normSq z)) volume := by
  simp_rw [log_normSq]
  exact TauCeti.locallyIntegrable_log_norm.smul (2 : ℝ)

variable {φ : ℂ → ℝ}

private theorem log_normSq_mul_laplacian_eq (a : ℂ) :
    (fun z ↦ Real.log (Complex.normSq (z - a)) * ((1 / 2 : ℝ) * Δ φ z)) =
      fun z ↦ -(2 * Real.pi) * (Δ φ z * TauCeti.planarNewtonianKernel (z - a)) := by
  funext z
  rw [log_normSq, TauCeti.planarNewtonianKernel_def]
  have hπ := Real.pi_pos
  field_simp

/-- The translated logarithmic term paired with a compactly supported test function
is absolutely integrable. -/
theorem integrable_log_normSq_sub_mul_laplacian (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable (fun z ↦ Real.log (Complex.normSq (z - a)) * ((1 / 2 : ℝ) * Δ φ z)) volume := by
  rw [log_normSq_mul_laplacian_eq]
  exact (TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hφ hc a).const_mul _

/-- The one-dimensional Poincaré–Lelong formula at an arbitrary point. -/
theorem integral_log_normSq_sub_mul_laplacian (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (a : ℂ) :
    (∫ z : ℂ, Real.log (Complex.normSq (z - a)) * ((1 / 2 : ℝ) * Δ φ z)) =
      2 * Real.pi * φ a := by
  rw [log_normSq_mul_laplacian_eq, integral_const_mul,
    TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ hc, neg_mul_neg]

/-- Integrability of the test integral in a normal coordinate. -/
theorem integrable_log_normSq_mul_laplacian (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun z ↦ Real.log (Complex.normSq z) * ((1 / 2 : ℝ) * Δ φ z)) volume := by
  simpa only [sub_zero] using integrable_log_normSq_sub_mul_laplacian hφ hc 0

/-- The normal coordinate contributes `2π` times evaluation on its zero locus. -/
theorem integral_log_normSq_mul_laplacian (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ z : ℂ, Real.log (Complex.normSq z) * ((1 / 2 : ℝ) * Δ φ z)) =
      2 * Real.pi * φ 0 := by
  simpa only [sub_zero] using integral_log_normSq_sub_mul_laplacian hφ hc 0

end LeanGeometry
