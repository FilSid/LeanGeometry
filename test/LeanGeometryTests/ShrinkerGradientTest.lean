module

import LeanGeometry.Geometry.Kahler.GradientTest
import Mathlib.Util.AssertNoSorry

/-! The cutoff derivative has precisely the mixed term controlled by the two energies. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f φ χ : FunR) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hψ : ContDiff ℝ 1 ψ) :
    let x := e.val.symm z
    let T := fun y ↦ η (f y) * ψ (φ y - f y)
    let u := φ - f
    let D := fun p : X → ℝ ↦ fderiv ℝ (p ∘ e.val.symm) z (hw.chartGradient u e z)
    D T = deriv η (f x) * ψ (u x) * hw.gradientPair u f x +
      η (f x) * deriv ψ (u x) * hw.gradientSq u x ∧
    (D (fun y ↦ χ y * T y) - χ x * D T) ^ 2 ≤
      T x ^ 2 * (hw.gradientSq χ x * hw.gradientSq u x) := by
  intro x T u D
  have ht := hw.fderiv_product_test f φ e hz hη hψ
  constructor
  · unfold u
    rw [hw.gradientPair_sub_left, hw.gradientPair_self]
    exact ht
  have he : D (fun y ↦ χ y * T y) = χ x * D T + T x * hw.gradientPair χ u x := by
    unfold D T u
    rw [hw.fderiv_product_test f φ e hz hη hψ]
    exact hw.fderiv_cutoff_test f φ χ e hz hη hψ
  rw [he, add_sub_cancel_left, mul_pow]
  exact mul_le_mul_of_nonneg_left (hw.gradientPair_sq_le χ u x) (sq_nonneg _)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_sub_left
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_product_test
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_cutoff_test
