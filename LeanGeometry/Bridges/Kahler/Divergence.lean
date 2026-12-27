module

public import LeanGeometry.Bridges.Kahler.DualField
public import LeanGeometry.Geometry.Kahler.RealGram
public import LeanGeometry.Geometry.Kahler.RealMetric
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Kähler divergence in the real chart model -/

public section
namespace KAWA

open Bundle MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

/-- In every preferred chart the Gram matrix is the realification of
the original Hermitian matrix in the model basis used by the volume measure. -/
theorem realMetric_chartGram (hw : IsKahler w) (p : X) {x : X}
    (hx : x ∈ (chartAt V p).source) :
    chartGramMatrix (realMetric hw) p x =
      realGram ((chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv)
        (metricMatrix w (achart V p) (chartAt V p x)) := by
  apply Matrix.ext
  intro i j
  rw [chartGramMatrix_apply, Geometry.Coordinates.Frame.chartBasisVecFiber,
    Geometry.Coordinates.Frame.chartBasisVecFiber, realMetric_inner_chart hw hx,
    metricMatrix_eval w (achart V p) ((chartAt V p).map_source hx),
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]
  rfl

theorem realMetric_log_density (hw : IsKahler w) (p : X) {z : V}
    (hz : z ∈ (chartAt V p).target) :
    fderiv ℝ (fun y ↦ Real.log (chartDensityOnE (realMetric hw) p (euclideanModelEquiv n y))) z =
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w (achart V p) y).det.re) z := by
  let b := (chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv
  rw [← realGram_log_fderiv b hw (achart V p) hz]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartAt V p).open_target.mem_nhds hz] with y hy
  have he : (extChartAt J p).symm (euclideanModelEquiv n y) = (chartAt V p).symm y := by
    change (chartAt V p).symm ((euclideanModelEquiv n).symm (euclideanModelEquiv n y)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [chartDensityOnE, he, chartDensity, realMetric_chartGram hw p ((chartAt V p).map_target hy),
    (chartAt V p).right_inv hy]

theorem kahler_divergence_eq_trace (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (ha : ∀ e z, z ∈ e.val.target → a.val e z = extDeriv (b.val e) z) (x : X) :
    Local.Formula.divergenceG (realMetric hw) (kahlerDualField hw b) x = metricTrace hw a x := by
  have hz := (chartAt V x).map_source (mem_chart_source V x)
  have h := kahlerDualField_divergence_sub_metricTrace (a := a) hw b (realMetric hw) x
    (ha (achart V x) _ hz)
  rw [realMetric_log_density hw x hz, sub_self] at h
  exact sub_eq_zero.mp h

end KAWA
