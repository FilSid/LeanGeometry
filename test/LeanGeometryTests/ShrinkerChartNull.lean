module

import LeanGeometry.Bridges.Kahler.ChartNull
import Mathlib.Util.AssertNoSorry

/-! # Null sets in noncompact complex charts -/

open LeanGeometry.Kahler KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (S : Set X) (hS : @MeasurableSet X (borel X) S)
    (h : ∀ e : Chart n X, volume {y : V | y ∈ e.val.target ∧ e.val.symm y ∈ S} = 0) :
    ∀ᵐ x ∂μ(w,hw), x ∉ S :=
  measure_eq_zero_iff_ae_notMem.mp (hw.volume_null_of_chart hS h)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.volume_null_of_chart
