module

public import LeanGeometry.Bridges.Kahler.MixedVolume

/-! # The normalized smooth top power as a measure

The diagonal mixed density against the reference metric gives
precisely the Riemannian measure of the new metric. A constant
normalization may be taken outside the density.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Weighting by all slots of a positive form gives its volume,
including an arbitrary nonnegative normalization. -/
theorem withDensity_mixed_const (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    {c : ℝ} (hc : 0 ≤ c) :
    μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (c * mixedDensity w (fun _ ↦ b) x)) =
      ENNReal.ofReal c • μ(b,hb) := by
  have he : (fun x ↦ ENNReal.ofReal (c * mixedDensity w (fun _ ↦ b) x)) =
      ENNReal.ofReal c • (fun x ↦ ENNReal.ofReal (mixedDensity w (fun _ ↦ b) x)) :=
    funext fun _ ↦ ENNReal.ofReal_mul hc
  rw [he,withDensity_smul _ (hw.mixedDensity_continuous _).measurable.ennreal_ofReal,
    ← hb.measureOfVolume_volume,hw.measureOfVolume_independent hb,measureOfVolume]
  congr 2
  funext x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := volumeLogRatio_chart hb.volume hw.volume e hz
  rw [e.val.left_inv hx,hb.volume_apply e hz,hw.volume_apply e hz] at h
  rw [h,Real.exp_log (div_pos (hb.det_pos e hz) (hw.det_pos e hz)),
    mixedDensity_apply,mixedDet_const]

end LeanGeometry.Kahler.IsPositiveForm
