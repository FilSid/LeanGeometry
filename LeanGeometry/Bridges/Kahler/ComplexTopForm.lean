module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # Top forms under a complex linear change of coordinates -/

public section
namespace LeanGeometry.Kahler

variable {n k : ℕ}
local notation "E" => (Fin n → ℂ)

/-- The complex orientation makes the real determinant nonnegative. -/
theorem det_restrictScalars_eq_normSq_det (L : E ≃L[ℂ] E) :
    LinearMap.det (L.restrictScalars ℝ : E →ₗ[ℝ] E) =
      Complex.normSq (LinearMap.det (L : E →ₗ[ℂ] E)) := by
  change LinearMap.det ((L : E →ₗ[ℂ] E).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- A complex-valued form of top real degree transforms by the absolute real
Jacobian on every tuple of vectors. -/
theorem topForm_comp_complexLinearEquiv (hk : k = n + n)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (L : E ≃L[ℂ] E) (v : Fin k → E) :
    A (L ∘ v) = |LinearMap.det (L.restrictScalars ℝ : E →ₗ[ℝ] E)| • A v := by
  have hd : Module.finrank ℝ E = k := by
    rw [finrank_real_of_complex E, Module.finrank_pi, Fintype.card_fin, two_mul, hk]
  let b := Module.finBasisOfFinrankEq ℝ E hd
  have hn : 0 ≤ LinearMap.det (L.restrictScalars ℝ : E →ₗ[ℝ] E) := by
    rw [det_restrictScalars_eq_normSq_det]
    exact Complex.normSq_nonneg _
  rw [abs_of_nonneg hn]
  exact DFunLike.congr_fun (AlternatingMap.compLinearMap_eq_det_smul b
    A.toAlternatingMap (L.restrictScalars ℝ : E →ₗ[ℝ] E)) v

/-- Absorb the inverse Jacobian in the linear hyperplane integral by applying
the inverse coordinate change to the arguments of the top form. -/
theorem abs_inv_det_smul_topForm (hk : k = n + n)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (L : E ≃L[ℂ] E) (v : Fin k → E) :
    |(LinearMap.det (L.restrictScalars ℝ : E →ₗ[ℝ] E))⁻¹| • A v = A (L.symm ∘ v) := by
  rw [topForm_comp_complexLinearEquiv hk A L.symm v]
  have he : LinearMap.det (L.symm.restrictScalars ℝ : E →ₗ[ℝ] E) =
      (LinearMap.det (L.restrictScalars ℝ : E →ₗ[ℝ] E))⁻¹ :=
    LinearEquiv.det_coe_symm (L.restrictScalars ℝ).toLinearEquiv
  rw [he]

end LeanGeometry.Kahler
