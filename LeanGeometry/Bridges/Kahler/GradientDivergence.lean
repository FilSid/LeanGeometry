module

public import LeanGeometry.Geometry.Kahler.GradientField
public import LeanGeometry.Geometry.Kahler.GradientDivergence
public import LeanGeometry.Geometry.Kahler.RealMetric
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Support
public import LeanGeometry.Geometry.Kahler.RealGram
import LeanGeometry.Geometry.Riemannian.Divergence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Integrating the divergence of a regular-locus gradient

The real Gram determinant and the complex determinant give densities
differing by a constant factor. We identify their logarithmic derivatives
in the original complex chart, using the real model as in KAWA's divergence
bridge. A compactly supported multiplier suffices on a noncompact space.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Bundle Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The real chart Gram matrix of a positive form, on any chart source. -/
theorem chartGramMatrix_eq_realGram (hw : IsPositiveForm w) (p : X) {x : X}
    (hx : x ∈ (chartAt V p).source) :
    chartGramMatrix (realMetricOfPositive w hw) p x =
      realGram ((chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv)
        (metricMatrix w (achart V p) (chartAt V p x)) := by
  apply Matrix.ext
  intro i j
  rw [chartGramMatrix_apply, Geometry.Coordinates.Frame.chartBasisVecFiber,
    Geometry.Coordinates.Frame.chartBasisVecFiber, realMetricOfPositive_inner w hw,
    realMetricAt_chart w hx,
    realMetricPairing_apply, metricMatrix_eval w (achart V p) ((chartAt V p).map_source hx),
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]
  rfl

/-- The transition from real Gram density to Hermitian determinant
introduces only a constant, which disappears after log differentiation. -/
theorem fderiv_log_chartDensityOnE (hw : IsPositiveForm w) (p : X) {z : V}
    (hz : z ∈ (chartAt V p).target) :
    fderiv ℝ (fun y ↦ Real.log (chartDensityOnE (realMetricOfPositive w hw) p
      (euclideanModelEquiv n y))) z =
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w (achart V p) y).det.re) z := by
  let b := (chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv
  have he : (fun y ↦ Real.log (chartDensityOnE (realMetricOfPositive w hw) p
      (euclideanModelEquiv n y))) =ᶠ[𝓝 z] fun y ↦ Real.log (Real.sqrt (realGram b 1).det) +
        Real.log (metricMatrix w (achart V p) y).det.re := by
    filter_upwards [(chartAt V p).open_target.mem_nhds hz] with y hy
    have hi : (extChartAt J p).symm (euclideanModelEquiv n y) = (chartAt V p).symm y := by
      change (chartAt V p).symm ((euclideanModelEquiv n).symm (euclideanModelEquiv n y)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [chartDensityOnE, hi, chartDensity, hw.chartGramMatrix_eq_realGram p ((chartAt V p).map_target hy),
      (chartAt V p).right_inv hy, realGram_density b (hw.posDef (achart V p) hy),
      Real.log_mul (Real.sqrt_pos.mpr (realGram_posDef b Matrix.PosDef.one).det_pos).ne'
        (hw.det_pos (achart V p) hy).ne']
  rw [he.fderiv_eq, fderiv_const_add]

private theorem divergence (hw : IsPositiveForm w) (t p : FunR) (x : X) :
    let e := achart V x
    let z := e.val x
    Local.Formula.divergenceG (realMetricOfPositive w hw) (hw.scaledGradientField t p) x =
      t x * (2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re) +
        hw.gradientPair t p x := by
  intro e z
  let q := euclideanModelEquiv n
  let U := fun y ↦ t (e.val.symm y) • hw.chartGradient p e y
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz : z ∈ e.val.target := e.val.map_source hx
  have he : fieldInChart x (hw.scaledGradientField t p) =ᶠ[𝓝 (q z)] q ∘ U ∘ q.symm :=
    hw.scaledGradientField_model_germ t p x hz
  rw [divergenceG_eq_trace_add_log_density, show extChartAt J x x = q z by rfl,
    he.fderiv_eq, he.self_of_nhds, trace_fderiv_conj, Function.comp_apply,
    Function.comp_apply, q.symm_apply_apply]
  have hd := q.comp_right_fderiv
    (f := fun y ↦ Real.log (chartDensityOnE (realMetricOfPositive w hw) x y)) (x := z)
  have h := hw.scaledGradient_divergence t p e hz
  dsimp only at h
  rw [show e.val.symm z = x from e.val.left_inv hx] at h
  refine Eq.trans ?_ h
  rw [← hw.fderiv_log_chartDensityOnE x hz]
  refine Eq.trans (congrArg (fun L : V →L[ℝ] ℝ ↦
    LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap + L (U z)) hd.symm) ?_
  have hu : U z = t x • hw.chartGradient p e z := by
    change t (e.val.symm z) • _ = _
    rw [show e.val.symm z = x from e.val.left_inv hx]
  rw [hu]
  rfl

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Integration by parts for the given Kähler volume on the regular
locus. Only the test function has to have compact support. -/
theorem integral_scaledGradient_divergence [T2Space X] [SigmaCompactSpace X]
    (hw : IsPositiveForm w) (t p : FunR) (ht : HasCompactSupport (t : X → ℝ)) :
    (∫ x, let e := achart V x
          let z := e.val x
          t x * (2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re) +
            hw.gradientPair t p x
      ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw))) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (Global.integral_divergence_eq_zero_of_hasCompactSupport
    (realMetricOfPositive w hw) (hw.scaledGradientField t p)
    (hw.scaledGradientField_hasCompactSupport t p ht))
  exact Eventually.of_forall fun x ↦ (hw.divergence t p x).symm

end LeanGeometry.Kahler.IsPositiveForm
