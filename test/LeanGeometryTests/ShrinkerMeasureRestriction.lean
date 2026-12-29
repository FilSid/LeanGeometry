module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureRestriction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (U : Opens X) [hU : Nonempty U] [SigmaCompactSpace U] :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace U := borel U
    μ(U,restrictClosed w U,positive_restrictClosed hw U).map (Subtype.val : U → X) =
      μ(X,w,hw).restrict (U : Set X) :=
  hw.map_volume_restrictClosed U

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_volume_restrictClosed

example (hw : IsPositiveForm w)
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    (g : OpenPartialHomeomorph Y (Fin d → ℂ)) (B : Opens (EuclideanSpace ℂ (Fin d)))
    (U : Opens X) [Nonempty U] [SigmaCompactSpace U]
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B)
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace U := borel U
    letI : MeasurableSpace Y := borel Y
    let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
    let P := fun x : U ↦ euclideanModelEquiv d (g (π x.val))
    let ν := μ(U,restrictClosed w U,positive_restrictClosed hw U)
    ((μ(X,w,hw).withDensity ρ).map π).restrict D =
      ((ν.withDensity (fun x ↦ ρ x.val)).map P).map (g.symm ∘ (euclideanModelEquiv d).symm) :=
  hw.map_volume_on_base_chart hπ g B U hU ρ hρ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_volume_on_base_chart
