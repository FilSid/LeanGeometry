module

public import LeanGeometry.Bridges.Kahler.WeakLevi
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # The Levi operator on smooth compactly supported tests

Apply weak differentiation in a fixed direction twice. The resulting
identity in the two real directions of a complex line transfers the
Levi operator from a test to a classical potential.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace
open scoped Distributions

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

private theorem integral_direction (hf : ContDiffOn ℝ 1 f U) (v : E) (η : 𝓓(U, ℝ)) :
    (∫ x, fderiv ℝ (η : E → ℝ) x v * f x) = -∫ x, η x * fderiv ℝ f x v := by
  have hi : LocallyIntegrableOn f U volume :=
    hf.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hd : ContinuousOn (fun x ↦ fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const
  have hw : TauCeti.HasWeakLineDerivOn volume U f (fun x ↦ fderiv ℝ f x v) v :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hi
      (hd.locallyIntegrableOn U.isOpen.measurableSet) fun x hx ↦
        ((hf.differentiableOn one_ne_zero).differentiableAt
          (U.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt v
  have h (x : E) : lineDeriv ℝ (η : E → ℝ) x v = fderiv ℝ (η : E → ℝ) x v :=
    (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [h, smul_eq_mul] using hw.integral_lineDeriv_smul_eq_neg_integral_smul η

private theorem contDiffOn_direction (hf : ContDiffOn ℝ 2 f U) (v : E) :
    ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ f x v) U := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen U.isOpen (by norm_num)
  exact h.clm_apply contDiffOn_const

private theorem integral_second (hf : ContDiffOn ℝ 2 f U) (v : E) (η : 𝓓(U, ℝ)) :
    (∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y v) x v * f x) =
      ∫ x, η x * fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
  let θ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ v η
  have hθ : ⇑θ = fun y ↦ fderiv ℝ (η : E → ℝ) y v := by
    funext y
    unfold θ
    rw [TestFunction.lineDerivCLM_apply_of_le le_top,
      (η.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv]
  have h := integral_direction (hf.of_le (by norm_num)) v θ
  rw [hθ, integral_direction (contDiffOn_direction hf v) v η, neg_neg] at h
  exact h

/-- Move the two directional derivatives of the weak Levi test to
a twice continuously differentiable potential on the open set. -/
theorem integral_weakLevi_eq (hf : ContDiffOn ℝ 2 f U) (v : E) (η : 𝓓(U, ℝ)) :
    (∫ x, weakLevi η v x * f x) = ∫ x, η x * weakLevi f v x := by
  have hloc : LocallyIntegrableOn f U volume :=
    hf.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hi (w : E) : Integrable
      (fun x ↦ η x * fderiv ℝ (fun y ↦ fderiv ℝ f y w) x w) := by
    have hc : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x w) U :=
      ((contDiffOn_direction hf w).continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply
        continuousOn_const
    exact η.integrable_smul (hc.locallyIntegrableOn U.isOpen.measurableSet)
  simp only [weakLevi, div_mul_eq_mul_div, ← mul_div_assoc, add_mul, mul_add]
  rw [integral_div, integral_div, integral_add (integrable_second_test_mul hloc η v)
    (integrable_second_test_mul hloc η (Complex.I • v)),
    integral_add (hi v) (hi (Complex.I • v)), integral_second hf, integral_second hf]

end LeanGeometry.Kahler
