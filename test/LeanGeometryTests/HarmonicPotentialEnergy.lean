module

import LeanGeometry.Analysis.HarmonicPotentialEnergy
import LeanGeometry.Bridges.Kahler.WeightedStokes
import LeanGeometry.Geometry.Kahler.GradientTest
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry

/-! The exponential tests on the weighted regular locus of Xu–Zhang §4. -/

open KAWA MeasureTheory LeanGeometry LeanGeometry.Kahler Set Real
open scoped Manifold ContDiff

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f φ G H : X → ℝ} {n : ℝ}

example (hm : Measurable f) (hp : Measurable φ)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x) (hH : ∀ x, 0 ≤ H x)
    (hi : Integrable f μ) (hmean : (∫ x, f x ∂μ) = n * μ.real univ)
    (hG : Integrable G μ) (hloc : ∀ R : ℝ, IntegrableOn H {x | f x < R} μ)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      ∀ a : ℝ, 0 < a →
      (∫ x, deriv η (f x) * exp (-a * φ x) * (2 * f x - G x) -
        a * (η (f x) * exp (-a * φ x) * (H x - 2 * f x)) ∂μ) = 0) :
    Integrable H μ ∧ (∫ x, H x ∂μ) = 2 * n * μ.real univ :=
  integral_energy_of_exponential_tests hm hp hf hφ hH hi hmean hG hloc htest

example (hi : Integrable f μ) (hmean : (∫ x, f x ∂μ) = n * μ.real univ)
    (hG : Integrable G μ ∧ (∫ x, G x ∂μ) ≤ 2 * n * μ.real univ)
    (hH : Integrable H μ ∧ (∫ x, H x ∂μ) = 2 * n * μ.real univ)
    (hn : ∀ x, 0 ≤ H x + G x - 4 * f x) :
    Integrable (fun x ↦ H x + G x - 4 * f x) μ ∧ (∫ x, H x + G x - 4 * f x ∂μ) = 0 :=
  integral_energy_sub_eq_zero hi hmean hG hH hn
end

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (f φ : FunR)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable (⇑f) (hw.weightedVolume f))
    (hmean : (∫ x, f x ∂(hw.weightedVolume f)) = n * (hw.weightedVolume f).real univ)
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f) ∧
      (∫ x, hw.gradientSq f x ∂(hw.weightedVolume f)) ≤ 2 * n * (hw.weightedVolume f).real univ)
    (hloc : ∀ R : ℝ, IntegrableOn (hw.gradientSq φ) {x | f x < R} (hw.weightedVolume f))
    (hp : ∀ x, hw.gradientPair f φ x = 2 * f x)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      ∀ a : ℝ, 0 < a →
      (∫ x, deriv η (f x) * exp (-a * φ x) * hw.gradientPair f (φ - f) x -
        a * (η (f x) * exp (-a * φ x) * hw.gradientPair φ (φ - f) x) ∂(hw.weightedVolume f)) = 0) :
    let μ := hw.weightedVolume f
    Integrable (hw.gradientSq φ) μ ∧ (∫ x, hw.gradientSq φ x ∂μ) = 2 * n * μ.real univ ∧
    Integrable (hw.gradientSq (φ - f)) μ ∧ (∫ x, hw.gradientSq (φ - f) x ∂μ) = 0 := by
  have h₁ (x : X) : hw.gradientPair f (φ - f) x = 2 * f x - hw.gradientSq f x := by
    rw [hw.gradientPair_comm f, hw.gradientPair_sub_left, hw.gradientPair_self,
      hw.gradientPair_comm φ, hp]
  have h₂ (x : X) : hw.gradientPair φ (φ - f) x = hw.gradientSq φ x - 2 * f x := by
    rw [hw.gradientPair_comm φ, hw.gradientPair_sub_left, hw.gradientPair_self, hp]
  have hH := integral_energy_of_exponential_tests f.contMDiff.continuous.measurable
    φ.contMDiff.continuous.measurable hf hφ (hw.gradientSq_nonneg φ) hi hmean hG.1 hloc
    (fun η hs hb a ha ↦ by simpa only [h₁, h₂] using htest η hs hb a ha)
  have he (x : X) : hw.gradientSq (φ - f) x =
      hw.gradientSq φ x + hw.gradientSq f x - 4 * f x := by
    rw [← hw.gradientPair_self, hw.gradientPair_sub_left, h₂, h₁]
    ring
  have hn (x : X) := hw.gradientSq_nonneg (φ - f) x
  simp_rw [he] at hn
  refine ⟨hH.1, hH.2, ?_⟩
  rw [funext he]
  exact integral_energy_sub_eq_zero hi hmean hG hH hn

assert_no_sorry LeanGeometry.integral_energy_of_exponential_tests
assert_no_sorry LeanGeometry.integral_energy_sub_eq_zero
