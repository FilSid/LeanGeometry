module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Local finiteness of the weighted Riemannian volume -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- Every compact set has finite weighted volume, for an arbitrary
smooth real weight and without completeness of the metric. -/
theorem IsPositiveForm.weightedVolume_isFiniteMeasureOnCompacts (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) : IsFiniteMeasureOnCompacts (hw.weightedVolume f) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)
    (realMetricOfPositive w hw)
  have : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  constructor
  intro K hK
  have hi : IntegrableOn (fun x ↦ Real.exp (-f x)) K μ :=
    f.contMDiff.continuous.neg.rexp.continuousOn.integrableOn_compact hK
  rw [IsPositiveForm.weightedVolume, withDensity_apply _ hK.measurableSet]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    fun x ↦ (Real.exp_pos (-f x)).le)).mp hi.2

end LeanGeometry.Kahler
