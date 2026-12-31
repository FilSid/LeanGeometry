module

import LeanGeometry.Analysis.PotentialEnergy
import LeanGeometry.Bridges.Kahler.WeightedStokes
import Mathlib.Util.AssertNoSorry

/-! Tests of the positive-part energy estimate in Xu–Zhang §4. -/

open LeanGeometry LeanGeometry.Kahler KAWA MeasureTheory Set
open scoped Manifold ContDiff

-- Keep the level set f = R in the tail, even if it has positive mass.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f G : X → ℝ} {n R : ℝ} (hm : Measurable f)
    (hmom : Integrable f μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
      Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1) * μ.real univ)
    (hR : n ≤ R)
    (htest : (∫ x, max (R - f x) 0 * (2 * n - 2 * f x) ∂μ) =
      ∫ x in {x | f x < R}, G x ∂μ) :
    (∫ x in {x | f x < R}, G x ∂μ) =
      2 * R * (∫ x in {x | R ≤ f x}, f x - n ∂μ) +
      2 * (∫ x in {x | f x < R}, f x * (f x - n) ∂μ) ∧
    (∫ x in {x | f x < R}, G x ∂μ) ≤ 2 * (∫ x, f x * (f x - n) ∂μ) ∧
    2 * (∫ x, f x * (f x - n) ∂μ) ≤ 2 * n * μ.real univ :=
  setIntegral_energy_of_posPart_test hm hmom hR htest

-- Only sublevel integrability of G enters. No smooth structure is needed.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f G : X → ℝ} {n : ℝ} (hm : Measurable f) (hG : ∀ x, 0 ≤ G x)
    (hmom : Integrable f μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
      Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1) * μ.real univ)
    (htest : ∀ R : ℝ, n ≤ R → IntegrableOn G {x | f x < R} μ ∧
      (∫ x, max (R - f x) 0 * (2 * n - 2 * f x) ∂μ) = ∫ x in {x | f x < R}, G x ∂μ) :
    Integrable G μ ∧ (∫ x, G x ∂μ) ≤ 2 * n * μ.real univ :=
  integrable_energy_of_posPart_test hm hG hmom htest

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

-- Use the drift equation and the weak test with gradient pairing −1_{f<R}|∇f|².
example (hw : IsPositiveForm w) (f : FunR) [IsFiniteMeasure (hw.weightedVolume f)]
    (hmom : Integrable (fun x ↦ f x) (hw.weightedVolume f) ∧
      (∫ x, f x ∂(hw.weightedVolume f)) = n * (hw.weightedVolume f).real univ ∧
      Integrable (fun x ↦ f x ^ 2) (hw.weightedVolume f) ∧
      (∫ x, f x ^ 2 ∂(hw.weightedVolume f)) ≤ n * (n + 1 : ℝ) * (hw.weightedVolume f).real univ)
    (hΔ : ∀ x, hw.driftLaplacian f f x = 2 * n - 2 * f x)
    (htest : ∀ R : ℝ, (n : ℝ) ≤ R →
      IntegrableOn (hw.gradientSq f) {x | f x < R} (hw.weightedVolume f) ∧
      (∫ x, max (R - f x) 0 * hw.driftLaplacian f f x ∂(hw.weightedVolume f)) =
        -(∫ x, {y | f y < R}.indicator (fun y ↦ -hw.gradientSq f y) x ∂(hw.weightedVolume f))) :
    Integrable (hw.gradientSq f) (hw.weightedVolume f) ∧
    (∫ x, hw.gradientSq f x ∂(hw.weightedVolume f)) ≤ 2 * n * (hw.weightedVolume f).real univ := by
  refine integrable_energy_of_posPart_test f.contMDiff.continuous.measurable
    (hw.gradientSq_nonneg f) hmom fun R hR ↦ ?_
  obtain ⟨hi, ht⟩ := htest R hR
  have hs : MeasurableSet {x | f x < R} :=
    measurableSet_lt f.contMDiff.continuous.measurable measurable_const
  simp_rw [hΔ] at ht
  rw [integral_indicator hs, integral_neg, neg_neg] at ht
  exact ⟨hi, ht⟩

assert_no_sorry LeanGeometry.setIntegral_energy_of_posPart_test
assert_no_sorry LeanGeometry.integrable_energy_of_posPart_test
