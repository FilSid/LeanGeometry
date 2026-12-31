module

import LeanGeometry.Analysis.PotentialMoments
import LeanGeometry.Bridges.Kahler.WeightedStokes
import Mathlib.Util.AssertNoSorry

/-! Apply the two moments to the weighted regular locus in Xu–Zhang §4. -/

open KAWA MeasureTheory LeanGeometry LeanGeometry.Kahler Set
open scoped Manifold ContDiff

example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {n : ℝ} {f : X → ℝ}
    (hn : 0 ≤ n) (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      (∫ x, η (f x) * (2 * n - 2 * f x) + deriv η (f x) * (2 * f x) ∂μ) = 0) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
    Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1) * μ.real univ :=
  potential_moments_of_smooth_tests hn hm hf htest

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (f φ : FunR)
    (hμ : IsFiniteMeasure (hw.weightedVolume f)) (hf : ∀ x, 0 ≤ f x)
    (hd : ∀ x, hw.driftLaplacian f φ x = 2 * n - 2 * f x)
    (hp : ∀ x, hw.gradientPair f φ x = 2 * f x)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      (∫ x, η (f x) * hw.driftLaplacian f φ x + deriv η (f x) * hw.gradientPair f φ x
        ∂(hw.weightedVolume f)) = 0) :
    let μ := hw.weightedVolume f
    Integrable (⇑f) μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
    Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1 : ℝ) * μ.real univ := by
  refine potential_moments_of_smooth_tests (Nat.cast_nonneg n) f.contMDiff.continuous.measurable
    hf (fun η hη hbd ↦ ?_)
  simpa only [hd, hp] using htest η hη hbd

assert_no_sorry LeanGeometry.potential_moments_of_smooth_tests

open Filter in
example : ∃ (η : ℕ → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
    (∀ j, ContDiff ℝ ∞ (η j) ∧ (∃ b, ∀ t, b ≤ t → η j t = 0) ∧
      ∀ t, 0 ≤ t → η j t ∈ Icc (0 : ℝ) 1 ∧ |deriv (η j) t| ≤ M) ∧
    ∀ t, 0 ≤ t → Monotone (fun j ↦ η j t) ∧
      ∀ᶠ j in atTop, η j t = 1 ∧ deriv (η j) t = 0 :=
  exists_smooth_potential_cutoffs

assert_no_sorry LeanGeometry.exists_smooth_potential_cutoffs
