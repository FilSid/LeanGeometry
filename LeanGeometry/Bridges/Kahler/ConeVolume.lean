module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
public import LeanGeometry.Geometry.Kahler.ConePotential
import LeanGeometry.Geometry.Kahler.ConeMeasure
import LeanGeometry.Geometry.Kahler.RealGram
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # The common measure on the regular locus

Normalize the holomorphic-frame density of a Kähler metric to the
determinant, corresponding to the top wedge divided by n!. The measure
of an arbitrary positive volume is then obtained by a ratio against the
Riemannian volume. No compactness or finiteness of the volume is required.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff ENNReal ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem measurable_ratio (Ω Θ : PositiveVolume n X) :
    Measurable (fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio Ω Θ x))) :=
  (volumeLogRatio Ω Θ).contMDiff.continuous.rexp.measurable.ennreal_ofReal

variable [T2Space X] [SigmaCompactSpace X]

/-- The Borel measure associated to a positive volume Ω, using a
reference Kähler metric on the regular locus. -/
@[expose] noncomputable def measureOfVolume (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    @Measure X (borel X) :=
  letI : MeasurableSpace X := borel X
  (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)).withDensity
    fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio Ω hw.volume x))

/-- The determinant density gives exactly the Riemannian volume. -/
theorem measureOfVolume_volume (hw : IsPositiveForm w) :
    hw.measureOfVolume hw.volume =
      riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw) := by
  have h : (fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio hw.volume hw.volume x))) = 1 := by
    funext x
    change ENNReal.ofReal (Real.exp (logDensityDiff hw.volume hw.volume x)) = 1
    simp [logDensityDiff]
  rw [measureOfVolume, h, withDensity_one]

/-- Scaling a positive volume by a smooth exponential is a change of
density on Borel measures. -/
theorem measureOfVolume_scaleVolume (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (p : FunR) : hw.measureOfVolume (scaleVolume Ω p) =
      (hw.measureOfVolume Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (p x))) := by
  unfold measureOfVolume
  rw [← withDensity_mul _ (measurable_ratio Ω hw.volume)
    p.contMDiff.continuous.rexp.measurable.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h : volumeLogRatio (scaleVolume Ω p) hw.volume x =
      volumeLogRatio Ω hw.volume x + p x := by
    have he : volumeLogRatio (scaleVolume Ω p) Ω x = p x := by rw [volumeLogRatio_scale]
    rw [← he, add_comm]
    change logDensityDiff _ _ x = logDensityDiff _ _ x + logDensityDiff _ _ x
    unfold logDensityDiff
    dsimp only
    rw [sub_add_sub_cancel]
  rw [h]

private theorem riemannian_ratio (hw : IsPositiveForm w) (hb : IsPositiveForm b) (x : X) :
    riemannianVolumeDensity (realMetricOfPositive w hw) (realMetricOfPositive b hb) x =
      Real.exp (volumeLogRatio hb.volume hw.volume x) := by
  let d := (chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv
  have hx : x ∈ (achart V x).val.source := mem_chart_source _ _
  have hz := (achart V x).val.map_source hx
  have hr := volumeLogRatio_chart hb.volume hw.volume (achart V x) hz
  rw [(achart V x).val.left_inv hx, hb.volume_apply _ hz, hw.volume_apply _ hz] at hr
  rw [hr, Real.exp_log (div_pos (hb.det_pos _ hz) (hw.det_pos _ hz)),
    riemannianVolumeDensity_apply_of_mem_chart_source _ _ x (mem_chart_source V x),
    chartDensity, chartDensity, hb.chartGramMatrix_eq_realGram x hx,
    hw.chartGramMatrix_eq_realGram x hx, show chartAt V x x = (achart V x).val x from rfl,
    realGram_density d (hb.posDef (achart V x) hz),
    realGram_density d (hw.posDef (achart V x) hz),
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr (realGram_posDef d Matrix.PosDef.one).det_pos).ne']

/-- Changing the reference metric does not change the Borel measure
of the given positive volume, including on noncompact regular loci. -/
theorem measureOfVolume_independent (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (Ω : PositiveVolume n X) : hb.measureOfVolume Ω = hw.measureOfVolume Ω := by
  have h : hb.measureOfVolume hb.volume = hw.measureOfVolume hb.volume := by
    rw [hb.measureOfVolume_volume, measureOfVolume,
      riemannianVolumeMeasure_eq_withDensity (realMetricOfPositive w hw) (realMetricOfPositive b hb)]
    simp_rw [hw.riemannian_ratio hb]
  rw [← scaleVolume_logRatio Ω hb.volume, hb.measureOfVolume_scaleVolume,
    hw.measureOfVolume_scaleVolume, h]

/-- The weighted soliton measure is the common measure associated
with the reference volume and its potential. -/
theorem weightedVolume_eq_withDensity (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) :
    hw.weightedVolume f = (hw.measureOfVolume Ω).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-hw.conePotential f Ω x))) := by
  have h := congrArg hw.measureOfVolume (hw.scaleVolume_neg_conePotential f Ω)
  rw [hw.measureOfVolume_scaleVolume, hw.measureOfVolume_scaleVolume, hw.measureOfVolume_volume] at h
  exact h.symm

/-- An almost everywhere additive shift of the canonical potential
identifies the Riemannian volume with the corresponding constant
multiple of the reference measure. -/
theorem volume_eq_smul_of_ae_conePotential_eq (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) {c : ℝ}
    (hc : ∀ᵐ x ∂(hw.weightedVolume f), hw.conePotential f Ω x = c + f x) :
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw) =
      ENNReal.ofReal (Real.exp (-c)) • hw.measureOfVolume Ω := by
  let : (hw.weightedVolume f).IsOpenPosMeasure := hw.weightedVolume_isOpenPosMeasure f
  have he := ((hw.conePotential f Ω).contMDiff.continuous.ae_eq_iff_eq (hw.weightedVolume f)
    ((continuous_const (y := c)).add f.contMDiff.continuous)).mp hc
  refine volume_eq_smul_of_weighted_eq (S := univ) (φ := hw.conePotential f Ω)
    (by simp) (by simp) f.contMDiff.continuous.measurable (fun x _ ↦ congrFun he x) ?_
  rw [Measure.restrict_univ, Measure.restrict_univ]
  exact hw.weightedVolume_eq_withDensity f Ω

end LeanGeometry.Kahler.IsPositiveForm
