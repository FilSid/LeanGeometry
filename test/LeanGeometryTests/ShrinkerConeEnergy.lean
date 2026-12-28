module

import LeanGeometry.Geometry.Kahler.ConeEnergy
import Mathlib.Util.AssertNoSorry

/-! Recover the geometric drift coefficient and zero energy of the
difference of the two potentials from the same family of tests. -/

open MeasureTheory LeanGeometry.Kahler
open scoped ContDiff

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]

example {n : ℕ} {κ : ℝ} {f φ G U : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x)
    (hg : ∀ x, 0 ≤ G x) (hi : Integrable G μ) (hc : Continuous U) (hU : ∀ x, 0 ≤ U x)
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) * (2 * f x - G x) +
        η (f x) * deriv ψ (φ x - f x) * U x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    κ = 2 * n ∧ ∀ x, U x = 0 := by
  have hu (x : X) : -f x ≤ φ x - f x := by
    rw [← zero_sub (f x)]
    exact sub_le_sub (hφ x) le_rfl
  obtain ⟨hd,he⟩ := drift_and_energy_eq_zero_of_smooth_tests (u := fun x ↦ φ x - f x)
    (d := 2 * n - κ) hf hu hg hi hc hU htest
  exact ⟨(sub_eq_zero.mp hd).symm, he⟩

assert_no_sorry LeanGeometry.Kahler.drift_and_energy_eq_zero_of_smooth_tests
assert_no_sorry LeanGeometry.Kahler.drift_and_energy_eq_zero_of_product_tests
