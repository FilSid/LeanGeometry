module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Hessian and straight lines in Euclidean leaf coordinates

The radial potential has Hessian equal to the constant metric. In these
coordinates the zero acceleration equation has a solution on all of `ℝ`
for each initial condition, and its local solutions are restrictions of lines.
-/

public section
namespace LeanGeometry.Kahler

open Set
open scoped ContDiff RealInnerProductSpace

/-- The Hessian of half the squared norm is the real inner product. -/
theorem fderiv_fderiv_eq_inner_of_two_mul_eq_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (h : ∀ x, 2 * f x = ‖x‖ ^ 2) (x u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = ⟪u, v⟫ := by
  have hf : f = (2 : ℝ)⁻¹ • (fun y : E ↦ ‖y‖ ^ 2) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    linarith [h y]
  have hdf : fderiv ℝ f = (innerSL ℝ (E := E) : E → E →L[ℝ] ℝ) := by
    rw [hf, fderiv_const_smul_field, fderiv_norm_sq, two_smul ℕ, ← two_smul ℝ, ← mul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rw [hdf, (innerSL ℝ (E := E)).hasFDerivAt.fderiv]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_add_sub_smul (x v : E) (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ x + (s - t₀) • v) v t := by
  simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t₀).smul_const v).const_add x

/-- Every initial point and velocity give a smooth curve on the whole real
line with constant velocity and zero acceleration. -/
theorem exists_contDiff_deriv_eq_const (x v : E) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ γ 0 = x ∧
      (∀ t, deriv γ t = v) ∧ (∀ t, deriv (deriv γ) t = 0) := by
  let γ : ℝ → E := fun t ↦ x + (t - 0) • v
  have hγ : deriv γ = fun _ ↦ v :=
    funext fun t ↦ (hasDerivAt_add_sub_smul x v 0 t).deriv
  refine ⟨γ, ?_, by simp [γ], fun t ↦ congrFun hγ t, fun t ↦ ?_⟩
  · unfold γ
    fun_prop
  · rw [hγ, deriv_const]

/-- A twice differentiable curve with zero acceleration on an open
preconnected set agrees there with the line determined by its initial data. -/
theorem eqOn_add_sub_smul_of_deriv_deriv_eq_zero
    {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S) {γ : ℝ → E}
    (hγ : DifferentiableOn ℝ γ S) (hv : DifferentiableOn ℝ (deriv γ) S)
    (hzero : ∀ t ∈ S, deriv (deriv γ) t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    EqOn γ (fun t ↦ γ t₀ + (t - t₀) • deriv γ t₀) S := by
  let l : ℝ → E := fun t ↦ γ t₀ + (t - t₀) • deriv γ t₀
  have hl (t : ℝ) : HasDerivAt l (deriv γ t₀) t :=
    hasDerivAt_add_sub_smul (γ t₀) (deriv γ t₀) t₀ t
  refine ho.eqOn_of_deriv_eq hc hγ (fun t _ ↦ (hl t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) ht₀ (by simp)
  rw [(hl t).deriv]
  exact ho.is_const_of_deriv_eq_zero hc hv hzero ht ht₀

end LeanGeometry.Kahler
