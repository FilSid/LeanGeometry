module

public import LeanGeometry.Bridges.Kahler.WeakLevi
public import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Directional Levi tests as derivatives of distributions

The ambient distribution takes complex values on real tests. A pair
of second directional derivatives gives twice the Levi test with the
normalization of the Kähler form.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace LineDeriv Distribution
open scoped Distributions ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

private theorem second_eval (hf : ContinuousOn f U) (v : E) (η : 𝓓(U, ℝ)) :
    (∂^{fun _ : Fin 2 ↦ v} (ofFun U (fun x ↦ (f x : ℂ)) volume ⊤)) η =
      ((∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y v) x v * f x : ℝ) : ℂ) := by
  have hi : LocallyIntegrableOn (fun x ↦ (f x : ℂ)) U volume :=
    (Complex.continuous_ofReal.comp_continuousOn hf).locallyIntegrableOn U.isOpen.measurableSet
  have hd (φ : 𝓓(U, ℝ)) : ⇑(∂_{v} φ : 𝓓(U, ℝ)) = fun x ↦ fderiv ℝ (φ : E → ℝ) x v := by
    funext x
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have he (T : 𝓓'(U, ℂ)) : (∂^{fun _ : Fin 2 ↦ v} T) η = T (∂_{v} (∂_{v} η)) := by
    simp [iteratedLineDerivOp_succ_left, Fin.tail_def]
  rw [he, ofFun_apply hi, hd, hd, ← integral_complex_ofReal]
  simp only [Complex.real_smul, Complex.ofReal_mul]

/-- Testing the true second derivatives against η uses the same
directions and volume measure as the weak Levi formulation. -/
theorem levi_distribution_apply (hf : ContinuousOn f U) (v : E) (η : 𝓓(U, ℝ)) :
    let T := ofFun U (fun x ↦ (f x : ℂ)) volume ⊤
    (∂^{fun _ : Fin 2 ↦ v} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v} T) η =
      ((2 * ∫ x, weakLevi η v x * f x : ℝ) : ℂ) := by
  intro T
  change (∂^{fun _ : Fin 2 ↦ v} T) η + (∂^{fun _ : Fin 2 ↦ Complex.I • v} T) η = _
  have hi : LocallyIntegrableOn f U volume := hf.locallyIntegrableOn U.isOpen.measurableSet
  unfold T
  rw [second_eval hf, second_eval hf, ← Complex.ofReal_add,
    ← integral_add (integrable_second_test_mul hi η v) (integrable_second_test_mul hi η _),
    ← integral_const_mul]
  refine congrArg Complex.ofReal (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only [weakLevi]
  ring

end LeanGeometry.Kahler
