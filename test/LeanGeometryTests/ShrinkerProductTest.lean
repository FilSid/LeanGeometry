module

import LeanGeometry.Geometry.Kahler.ConeProductTest
import LeanGeometry.Geometry.Kahler.ConeRegular
import Mathlib.Util.AssertNoSorry

/-! # From compact smooth tests to regular-locus rigidity -/

open KAWA LeanGeometry.Kahler Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MeasurableSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

-- With normalized potentials the drift is 2n−κ. The energy of φ−f
-- on sublevels and the uncut product tests are both consequences.
example (hw : IsPositiveForm w) (f φ : FunR) {κ : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x)
    (hu : ∀ b : ℝ, ∃ C, ∀ x, f x ≤ b → |φ x - f x| ≤ C)
    (hpair : ∀ x, hw.gradientPair φ f x = 2 * f x)
    (hG : Integrable (hw.gradientSq f) μ)
    (hcut : ∀ b : ℝ, ∃ (B M : ℝ) (χ : ℕ → FunR),
      (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
      (∀ j x, χ j x ≠ 0 → f x ≤ B) ∧
      (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) ∧
      (∀ j, (∫ x, hw.gradientSq (χ j) x ∂μ) ≤ M) ∧
      Tendsto (fun j ↦ ∫ x in {x | f x ≤ b}, hw.gradientSq (χ j) x ∂μ) atTop (𝓝 0))
    (htest : ∀ T : FunR, HasCompactSupport T →
      (∫ x, T x * (2 * n - κ) + hw.gradientPair T (φ - f) x ∂μ) = 0) :
    κ = 2 * n ∧ (∃ c : ℝ, ∀ x, φ x = c + f x) ∧
      hw.ricci = 0 ∧ ddC n X f = w ∧ ∀ x, hw.gradientSq f x = 2 * f x := by
  refine hw.ricci_eq_zero_of_smooth_tests hs hp hf hφ hG ?_ ?_
  · intro e z hz
    rw [← hw.gradientPair_apply φ f e hz, hpair]
  · intro η ψ hη hψ hb
    simpa only [zero_add] using hw.product_tests_of_compact_support f φ (c := 0) ⟨0,hf⟩ hu
      (by simpa only [zero_add] using hpair) hG hcut htest η ψ hη hψ hb

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.product_tests_of_compact_support
