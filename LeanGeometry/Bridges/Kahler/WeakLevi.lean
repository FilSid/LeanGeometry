module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Scalar tests for the Levi form in one Euclidean chart

The chart convention for a real potential pairs a real direction
with its rotation by multiplication by `I`. In weak identities the same
operator acts on test functions. All integrals below are over the whole
Euclidean space, with the test function localizing them to the open set.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace
open scoped Distributions

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f g : EuclideanSpace ℂ (Fin n) → ℝ}

/-- Half the sum of the two real directional second derivatives in a
complex line, with no unit-length convention on the direction. -/
@[expose] noncomputable def weakLevi (f : E → ℝ) (v x : E) : ℝ :=
  (fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v +
    fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • v)) x (Complex.I • v)) / 2

private theorem continuousOn_second (hf : ContDiffOn ℝ 2 f U) (v : E) :
    ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v) U := by
  have h₁ : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen U.isOpen (by norm_num)
  have h₂ : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y v) U := h₁.clm_apply contDiffOn_const
  exact (h₂.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const

theorem continuousOn_weakLevi (hf : ContDiffOn ℝ 2 f U) (v : E) :
    ContinuousOn (weakLevi f v) U :=
  ((continuousOn_second hf v).add (continuousOn_second hf (Complex.I • v))).div_const 2

private noncomputable def secondTest (η : 𝓓(U, ℝ)) (v : E) : 𝓓(U, ℝ) :=
  TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM ℝ v η : 𝓓(U, ℝ))

private theorem secondTest_apply (η : 𝓓(U, ℝ)) (v : E) :
    ⇑(secondTest η v) = fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y v) x v := by
  have hd (φ : 𝓓(U, ℝ)) :
      ⇑(TestFunction.lineDerivCLM ℝ v φ : 𝓓(U, ℝ)) =
        fun x ↦ fderiv ℝ (φ : E → ℝ) x v := by
    funext x
    rw [TestFunction.lineDerivCLM_apply_of_le le_top,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [secondTest, hd, hd]

/-- Both differentiations preserve support inside the given open set. -/
theorem weakLevi_test_zero_of_notMem (η : 𝓓(U, ℝ)) (v : E) {x : E} (hx : x ∉ U) :
    weakLevi η v x = 0 := by
  rw [weakLevi, ← congrFun (secondTest_apply η v) x,
    ← congrFun (secondTest_apply η (Complex.I • v)) x]
  simp [(secondTest η v).zero_on_compl hx, (secondTest η (Complex.I • v)).zero_on_compl hx]

theorem integrable_second_test_mul (hf : LocallyIntegrableOn f U volume)
    (η : 𝓓(U, ℝ)) (v : E) :
    Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y v) x v * f x) := by
  have h := (secondTest η v).integrable_smul hf
  rw [secondTest_apply] at h
  exact h

theorem integrable_weakLevi_test_mul (hf : LocallyIntegrableOn f U volume)
    (η : 𝓓(U, ℝ)) (v : E) :
    Integrable (fun x ↦ weakLevi η v x * f x) := by
  simp only [weakLevi, div_mul_eq_mul_div, add_mul]
  exact ((integrable_second_test_mul hf η v).add
    (integrable_second_test_mul hf η (Complex.I • v))).div_const 2

/-- Two continuous scalar fields on the open set agreeing on test
functions agree pointwise there, regardless of their exterior values. -/
theorem eqOn_of_integral_test_mul_eq (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ η : 𝓓(U, ℝ), (∫ x, η x * f x) = ∫ x, η x * g x) :
    Set.EqOn f g U := by
  have hloc : LocallyIntegrableOn (f - g) U volume :=
    (hf.sub hg).locallyIntegrableOn U.isOpen.measurableSet
  have hz := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun η hη hc hs ↦ by
      let φ : 𝓓(U, ℝ) := ⟨η, hη, hc, hs⟩
      have hi : Integrable (fun x ↦ η x • f x) := φ.integrable_smul (hf.locallyIntegrableOn
        (μ := volume) U.isOpen.measurableSet)
      have hj : Integrable (fun x ↦ η x • g x) := φ.integrable_smul (hg.locallyIntegrableOn
        (μ := volume) U.isOpen.measurableSet)
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub hi hj, sub_eq_zero]
      exact h φ
  have he : f =ᵐ[volume.restrict U] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
    filter_upwards [hz] with x hx hxU
    exact sub_eq_zero.mp (hx hxU)
  exact Measure.eqOn_open_of_ae_eq he U.isOpen hf hg

end LeanGeometry.Kahler
