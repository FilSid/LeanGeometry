module

public import LeanGeometry.Bridges.Kahler.ConeVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Chartwise null sets for the noncompact Riemannian volume

A measurable exceptional set null in every complex chart has zero
volume for the real metric. This uses the local Haar densities of the
given metric and countable summation of the partition of unity.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set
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

/-- Nullity for all chart representatives implies nullity for the
Riemannian volume, without compactness. -/
theorem volume_null_of_chart (hw : IsPositiveForm w) {S : Set X} (hS : @MeasurableSet X (borel X) S)
    (h : ∀ e : Chart n X, MeasureTheory.volume {y : V | y ∈ e.val.target ∧ e.val.symm y ∈ S} = 0) :
    μ(w,hw) S = 0 := by
  let : MeasurableSpace Eu := borel Eu
  let : BorelSpace Eu := ⟨rfl⟩
  let ν := DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := Eu)
  let L := (euclideanModelEquiv n).symm
  let g := realMetricOfPositive w hw
  have hloc (x : X) :
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure
        (I := J) g x S = 0 := by
    let e := achart V x
    let A : Set V := {y | y ∈ e.val.target ∧ e.val.symm y ∈ S}
    have hn : ν (L ⁻¹' A) = 0 := by
      have he : MeasurableEmbedding (L : Eu → V) :=
        L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      rw [← he.map_apply]
      exact Measure.absolutelyContinuous_isAddHaarMeasure (ν.map L) MeasureTheory.volume (h e)
    have he : ∀ᵐ y ∂ν.restrict (extChartAt J x).target, (extChartAt J x).symm y ∉ S := by
      rw [ae_restrict_iff' (measurableSet_extChartAt_target (I := J) x)]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with y hy
      intro ht hs
      rw [extChartAt_target] at ht
      exact hy ⟨ht.1, hs⟩
    rw [← setLIntegral_one, chartLocalMeasure_setLintegral_indicator g x hS measurable_const]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [he] with y hy
    simp only [Set.indicator_of_notMem hy, mul_zero, Pi.zero_apply]
  refine le_antisymm ((vol_le_tsum_chart g hS).trans ?_) bot_le
  simp [hloc]

end LeanGeometry.Kahler.IsPositiveForm
