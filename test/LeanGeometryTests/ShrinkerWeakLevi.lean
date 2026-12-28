module

import LeanGeometry.Bridges.Kahler.WeakLevi
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory TopologicalSpace
open scoped Distributions

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f g : EuclideanSpace ℂ (Fin n) → ℝ}

example (v x : E) : weakLevi f v x =
    (fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v +
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Complex.I • v)) x (Complex.I • v)) / 2 := rfl

example (hf : ContDiffOn ℝ 2 f U) (v : E) : ContinuousOn (weakLevi f v) U :=
  continuousOn_weakLevi hf v

example (η : 𝓓(U, ℝ)) (v : E) {x : E} (hx : x ∉ U) : weakLevi η v x = 0 :=
  weakLevi_test_zero_of_notMem η v hx

example (hf : LocallyIntegrableOn f U volume) (η : 𝓓(U, ℝ)) (v : E) :
    Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y v) x v * f x) :=
  integrable_second_test_mul hf η v

example (hf : LocallyIntegrableOn f U volume) (η : 𝓓(U, ℝ)) (v : E) :
    Integrable (fun x ↦ weakLevi η v x * f x) :=
  integrable_weakLevi_test_mul hf η v

example (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ η : 𝓓(U, ℝ), (∫ x, η x * f x) = ∫ x, η x * g x) :
    Set.EqOn f g U :=
  eqOn_of_integral_test_mul_eq hf hg h

assert_no_sorry LeanGeometry.Kahler.weakLevi
assert_no_sorry LeanGeometry.Kahler.continuousOn_weakLevi
assert_no_sorry LeanGeometry.Kahler.weakLevi_test_zero_of_notMem
assert_no_sorry LeanGeometry.Kahler.integrable_second_test_mul
assert_no_sorry LeanGeometry.Kahler.integrable_weakLevi_test_mul
assert_no_sorry LeanGeometry.Kahler.eqOn_of_integral_test_mul_eq
