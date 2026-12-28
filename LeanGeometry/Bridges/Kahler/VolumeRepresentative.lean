module

public import LeanGeometry.Bridges.Kahler.ChartNull
public import LeanGeometry.Geometry.Kahler.ChartRepresentative
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Transport of almost-everywhere equality to the Kähler volume

The chart representatives may differ from the weak potential on
different exceptional sets. Their compatibility with one continuous
function suffices for a single almost-everywhere equality.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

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

/-- Almost-everywhere agreement in the Euclidean charts yields
agreement in the volume of the original metric. -/
theorem ae_eq_of_chart_representative (hw : IsPositiveForm w) (U : Opens X)
    (ψ f : X → ℝ) (hψ : @Measurable X ℝ (borel X) _ ψ) (hf : ContinuousOn f U)
    (he : ∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[
      (MeasureTheory.volume : Measure E).restrict (potentialDomain e U : Set E)] (f ∘ (euclideanChart e).symm)) :
    letI : MeasurableSpace X := borel X
    ψ =ᵐ[μ(w,hw).restrict (U : Set X)] f := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let g := (U : Set X).piecewise f (fun _ ↦ 0)
  have hg : Measurable g :=
    hf.measurable_piecewise continuousOn_const U.isOpen.measurableSet
  let S := (U : Set X) ∩ {x | ψ x ≠ g x}
  have hS : MeasurableSet S :=
    U.isOpen.measurableSet.inter (measurableSet_eq_fun hψ hg).compl
  have hn : μ(w,hw) S = 0 := by
    apply hw.volume_null_of_chart hS
    intro e
    let q := euclideanModelEquiv n
    let A := {z : E | z ∈ potentialDomain e U ∧
      ψ ((euclideanChart e).symm z) ≠ f ((euclideanChart e).symm z)}
    have ha : MeasureTheory.volume A = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have h := he e
      rw [EventuallyEq, ae_restrict_iff' (potentialDomain e U).isOpen.measurableSet] at h
      filter_upwards [h] with z hz
      exact fun h' ↦ h'.2 (hz h'.1)
    have hq : MeasurableEmbedding (q : V → E) :=
      q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hz : MeasureTheory.volume (q ⁻¹' A) = 0 := by
      rw [← hq.map_apply]
      exact Measure.absolutelyContinuous_isAddHaarMeasure (MeasureTheory.volume.map q) MeasureTheory.volume ha
    apply measure_mono_null _ hz
    rintro z ⟨hz',hu,hne⟩
    change (q.symm (q z) ∈ e.val.target ∧ e.val.symm (q.symm (q z)) ∈ U) ∧
      ψ (e.val.symm (q.symm (q z))) ≠ f (e.val.symm (q.symm (q z)))
    simp only [q.symm_apply_apply]
    exact ⟨⟨hz',hu⟩,by simpa [g,hu] using hne⟩
  rw [EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx
  intro hu
  have hh : ψ x = g x := Classical.byContradiction fun h ↦ hx ⟨hu,h⟩
  simpa [g,hu] using hh

end LeanGeometry.Kahler.IsPositiveForm
