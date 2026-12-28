module

import LeanGeometry.Geometry.Kahler.ConeRegular
import Mathlib.Util.AssertNoSorry

/-! The same Kähler form, weighted identity, potentials and flow supply every conclusion. -/

open LeanGeometry.Kahler KAWA Set MeasureTheory Real
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [MeasurableSpace X] [OpensMeasurableSpace X]
    [PreconnectedSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (hw : IsPositiveForm w) {f φ : FunR} {κ : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable (hw.gradientSq f) μ)
    (hpair : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) = 2 * f (e.val.symm z))
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) * (2 * f x - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t) :
    κ = 2 * n ∧ (∃ c : ℝ, ∀ x, φ x = c + f x) ∧
      hw.ricci = 0 ∧ ddC n X f = w ∧ (∀ x, hw.gradientSq f x = 2 * f x) ∧
      (∀ x t, f (Φ t x) = exp (2 * t) * f x) ∧
      let P := {x : X // 0 < f x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * f x.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * f x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * f x.val))) x.val) := by
  obtain ⟨hk,he,hr,hd,hen⟩ := hw.ricci_eq_zero_of_smooth_tests
    hs hp hf hφ hi hpair htest
  exact ⟨hk,he,hr,hd,hen,(hw.potential_flow Φ hen hflow).2,hw.radial_homeomorph Φ hen hflow⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_eq_zero_of_smooth_tests
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_eq_zero_of_product_tests
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.potential_flow
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.radial_homeomorph
