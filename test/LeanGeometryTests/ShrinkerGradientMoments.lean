module

import LeanGeometry.Bridges.Kahler.GradientMoments
import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory LeanGeometry.Kahler
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (f : FunR) :
    hw.HasFiniteGradientMoments f ↔
      let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ x, ENNReal.ofReal ((Real.sqrt (hw.gradientSq f x)) ^ q) *
          ENNReal.ofReal (Real.exp (-f x)) ∂μ) < ⊤ :=
  Iff.rfl

example (hw : IsPositiveForm w) (f : FunR) :
    hw.HasFiniteGradientMoments f ↔
      ∀ q : ℝ, 0 ≤ q →
        Integrable (fun x ↦ (Real.sqrt (hw.gradientSq f x)) ^ q) (hw.weightedVolume f) :=
  hw.hasFiniteGradientMoments_iff_integrable f

example (hw : IsPositiveForm w) (f : FunR)
    (hm : let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
          ∀ q : ℝ, 0 ≤ q →
            (∫⁻ x, ENNReal.ofReal ((Real.sqrt (hw.gradientSq f x)) ^ q) *
              ENNReal.ofReal (Real.exp (-f x)) ∂((n.factorial : ℝ≥0∞) • μ)) < ⊤) :
    IsFiniteMeasure (hw.weightedVolume f) ∧ Integrable (hw.gradientSq f) (hw.weightedVolume f) :=
  hw.weightedVolume_of_finiteGradientMoments f
    ((hw.hasFiniteGradientMoments_iff_factorial_smul f).mpr hm)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.HasFiniteGradientMoments
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasFiniteGradientMoments_iff_factorial_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasFiniteGradientMoments_iff_integrable
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.weightedVolume_of_finiteGradientMoments
