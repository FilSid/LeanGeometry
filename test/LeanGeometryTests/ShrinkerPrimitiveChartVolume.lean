module

import LeanGeometry.Bridges.Kahler.PrimitiveChartVolume
import Mathlib.Util.AssertNoSorry

/-! # Equivalence of metric and chart almost everywhere assertions -/

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Eu" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (P : X → Prop) :
    (∀ᵐ x ∂μ(w,hw), P x) ↔ ∀ e : Chart n X, ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      P ((euclideanChart e).symm y) :=
  IsPositiveForm.ae_volume_iff_potentialDomain hw P

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ae_volume_iff_potentialDomain
