module

import LeanGeometry.Bridges.Kahler.WeakLocalDDC
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped ContDiff

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

example {U : Set V} (hU : IsOpen U) {f φ : V → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    {A B : V → V} (hA : ContDiff ℂ 1 A) (hB : ContDiff ℂ 1 B)
    (hdivA : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (A z)) = 0)
    (hdivB : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (B z)) = 0)
    (hdivIA : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (I • A z)) = 0)
    (hdivIB : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (I • B z)) = 0) :
    Integrable (fun z ↦ f z * localDDC φ z ![A z,B z]) ∧
    Integrable (fun z ↦ φ z * localDDC f z ![A z,B z]) ∧
    (∫ z, f z * localDDC φ z ![A z,B z]) = ∫ z, φ z * localDDC f z ![A z,B z] :=
  integral_mul_localDDC_of_contDiffOn_of_divergenceFree hU hf hφ hc hs hA hB hdivA hdivB
    hdivIA hdivIB

assert_no_sorry LeanGeometry.Kahler.integral_mul_localDDC_of_contDiffOn_of_divergenceFree
