module

public import LeanGeometry.Geometry.Kahler.MixedDensity
public import LeanGeometry.Bridges.Kahler.ConeVolume

/-! # Changing the metric used to integrate a mixed top wedge

The mixed numerator is independent of the background volume. The change
of variables for the latter cancels its determinant in the denominator.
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

/-- The integral representing a mixed top power is independent of the
reference positive metric. No finite total volume assumption is needed. -/
theorem integral_mixedDensity_independent (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (t : X → ℝ) (A : Fin n → ↥(closedForms n X)) :
    (∫ x, t x * mixedDensity w A x ∂μ(w,hw)) = ∫ x, t x * mixedDensity b A x ∂μ(b,hb) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal
      (Real.exp (volumeLogRatio hb.volume hw.volume x))) :=
    (volumeLogRatio hb.volume hw.volume).contMDiff.continuous.rexp.measurable.ennreal_ofReal
  rw [← hb.measureOfVolume_volume, hw.measureOfVolume_independent hb, measureOfVolume,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have he := volumeLogRatio_chart hb.volume hw.volume e hz
  rw [e.val.left_inv hx, hb.volume_apply e hz, hw.volume_apply e hz] at he
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, he,
    Real.exp_log (div_pos (hb.det_pos e hz) (hw.det_pos e hz)),
    mixedDensity_apply w, mixedDensity_apply b]
  rw [mul_left_comm, div_mul_div_cancel₀' (hb.det_pos e hz).ne']

end LeanGeometry.Kahler.IsPositiveForm
