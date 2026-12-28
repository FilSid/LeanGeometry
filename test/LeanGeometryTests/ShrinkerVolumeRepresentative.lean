module

import LeanGeometry.Bridges.Kahler.VolumeRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (U : Opens X)
    (ψ f : X → ℝ) (hψ : @Measurable X ℝ (borel X) _ ψ) (hf : ContinuousOn f U)
    (he : ∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[
      (MeasureTheory.volume : Measure E).restrict (potentialDomain e U : Set E)] (f ∘ (euclideanChart e).symm)) :
    letI : MeasurableSpace X := borel X
    ψ =ᵐ[μ(w,hw).restrict (U : Set X)] f := by
  exact hw.ae_eq_of_chart_representative U ψ f hψ hf he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ae_eq_of_chart_representative
