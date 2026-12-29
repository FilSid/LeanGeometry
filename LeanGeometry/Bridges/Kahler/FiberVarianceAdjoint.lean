module

public import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Differentiating the transpose of a variable-coefficient test

For the weak adjoint equation, each coefficient starts inside the
directional derivatives of a distribution. The product rule puts
the derivatives on the distribution and exhibits all lower-order terms.
-/

public section
namespace LeanGeometry.Kahler

open Distribution TopologicalSpace LineDeriv
open scoped Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
    {a : E → ℝ}

/-- The derivative of a smooth real coefficient in a fixed direction is smooth. -/
theorem smooth_directional_coefficient (ha : ContDiff ℝ ∞ a) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ a x v) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem line_test_mul (ha : ContDiff ℝ ∞ a) (v : E) (η : 𝓓(U, ℝ)) :
    ∂_{v} (TestFunction.smulLeftCLM ha η) =
      TestFunction.smulLeftCLM ha (∂_{v} η) +
        TestFunction.smulLeftCLM (smooth_directional_coefficient ha v) η := by
  ext x
  have he : ⇑(TestFunction.smulLeftCLM ha η) = fun y ↦ a y * η y :=
    funext fun y ↦ TestFunction.smulLeftCLM_apply ha η y
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, he, fderiv_fun_mul (ha.differentiable (by simp) x)
    (η.contDiff.differentiable (by simp) x)]
  change _ = TestFunction.smulLeftCLM ha (∂_{v} η) x +
    TestFunction.smulLeftCLM (smooth_directional_coefficient ha v) η x
  rw [TestFunction.smulLeftCLM_apply, TestFunction.smulLeftCLM_apply, TestFunction.lineDerivOp_apply_eq_fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Product rule for a smooth real coefficient and a complex distribution. -/
theorem lineDeriv_mul_distribution (ha : ContDiff ℝ ∞ a) (v : E) (T : 𝓓'(U, ℂ)) :
    ∂_{v} (smulLeftCLM ha T) =
      smulLeftCLM ha (∂_{v} T) + smulLeftCLM (smooth_directional_coefficient ha v) T := by
  ext η
  change _ = smulLeftCLM ha (∂_{v} T) η + smulLeftCLM (smooth_directional_coefficient ha v) T η
  simp only [Distribution.lineDerivOp_apply_apply, smulLeftCLM_apply, line_test_mul,
    map_neg, map_add]
  abel

/-- A repeated direction preserves the coefficient of the principal
term and produces first and zeroth order corrections. -/
theorem second_lineDeriv_mul_distribution (ha : ContDiff ℝ ∞ a) (v : E) (T : 𝓓'(U, ℂ)) :
    ∂_{v} (∂_{v} (smulLeftCLM ha T)) =
      smulLeftCLM ha (∂_{v} (∂_{v} T)) +
        (2 : ℂ) • smulLeftCLM (smooth_directional_coefficient ha v) (∂_{v} T) +
        smulLeftCLM (smooth_directional_coefficient (smooth_directional_coefficient ha v) v) T := by
  rw [lineDeriv_mul_distribution ha v T, lineDerivOp_add,
    lineDeriv_mul_distribution ha, lineDeriv_mul_distribution]
  have double (S : 𝓓'(U, ℂ)) : (2 : ℂ) • S = S + S := by
    ext η
    change (2 : ℂ) * S η = S η + S η
    exact two_mul _
  rw [double]
  abel

end LeanGeometry.Kahler
