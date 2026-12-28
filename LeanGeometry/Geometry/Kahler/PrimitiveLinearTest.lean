module

public import LeanGeometry.Geometry.Complex.ChartHessian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Directional derivatives from a pair of trace tests

Multiplying by the real linear coordinate dual to v produces exactly
half the derivative in direction v in the Levi trace product rule.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ContDiff

variable {d : ℕ}
local notation "V" => (Fin d → ℂ)

private theorem second_product (f : V →L[ℝ] ℝ) {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x a : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y * φ y)) x a a =
      f x * fderiv ℝ (fderiv ℝ φ) x a a + 2 * f a * fderiv ℝ φ x a := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd' : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h : fderiv ℝ (fun y ↦ f y * φ y) =
      (f : V → ℝ) • fderiv ℝ φ + φ • (fun _ : V ↦ f) := by
    funext y
    rw [(f.hasFDerivAt.fun_mul (hd y).hasFDerivAt).fderiv]
    rfl
  have he := (f.hasFDerivAt.smul (hd' x).hasFDerivAt).add
    ((hd x).hasFDerivAt.smul (hasFDerivAt_const f x))
  rw [h,he.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,smul_zero,zero_add]
  ring

private noncomputable def linearTest (v : V) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ∑ i, ((v i).re * (y i).re + (v i).im * (y i).im)
      map_add' := by
        intro x y
        simp only [Pi.add_apply,add_re,add_im,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply,smul_re,smul_im,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }

private theorem linearTest_repr (v : V) :
    ∑ i : Fin d, ((linearTest v (Pi.single i 1)) • (Pi.single i 1 : V) +
      linearTest v (I • Pi.single i 1) • (I • (Pi.single i 1 : V))) = v := by
  have he (i : Fin d) : linearTest v (Pi.single i 1) = (v i).re := by
    change (∑ j, ((v j).re * ((Pi.single i 1 : V) j).re +
      (v j).im * ((Pi.single i 1 : V) j).im)) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  have hi (i : Fin d) : linearTest v (I • Pi.single i 1) = (v i).im := by
    change (∑ j, ((v j).re * ((I • (Pi.single i 1 : V)) j).re +
      (v j).im * ((I • (Pi.single i 1 : V)) j).im)) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [he,hi,Complex.real_smul]
  · intro i _ h
    simp [Pi.single_eq_of_ne h.symm]
  · simp

/-- Each directional derivative is twice the commutator of the flat
Levi trace and multiplication by a suitable real linear function. -/
theorem exists_levi_trace_product (v : V) :
    ∃ f : V →L[ℝ] ℝ, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ x,
      (leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ f y * φ y)) x)).trace.re =
        f x * (leviMatrix (fderiv ℝ (fderiv ℝ φ) x)).trace.re +
          fderiv ℝ φ x v / 2 := by
  refine ⟨linearTest v,?_⟩
  intro φ hφ x
  have hr := congrArg (fderiv ℝ φ x) (linearTest_repr v)
  rw [← hr]
  simp only [Matrix.trace,Matrix.diag_apply,leviMatrix,Matrix.of_apply,leviValue,re_sum,
    second_product _ hφ,map_sum,map_add,map_smul,smul_eq_mul,Finset.mul_sum,
    Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end LeanGeometry.Kahler
