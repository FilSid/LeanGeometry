module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealCoordinates
public import LeanGeometry.Bridges.Kahler.ShrinkerRealHessian
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.ShrinkerRealPair

/-! # Real Ricci contraction and the shrinker equation

In the chart basis, the diagonal sum defining the real Ricci tensor
is the trace of the real Kähler curvature. The same metric and potential
then satisfy the bilinear equation in DifferentialGeometry.
-/

public section
namespace LeanGeometry.Kahler

open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "Idx" => Fin (Module.finrank ℝ E)

/-- Equality of the real and Kähler Ricci contractions throughout the chart. -/
theorem IsPositiveForm.chartRicciTensor_eq_chartRealMetric (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i k : Idx) :
    chartRicciTensor g x i k y = chartRealMetric hw.ricci (achart V x) y (b i) (b k) := by
  let e := achart V x
  rw [chartRicciTensor_def, chartRealMetric_symm hw.ricci e hy,
    ← hw.chartRealCurvature_ricci e hy, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact hw.chartRiemannTensor_eq_realCurvature hg x hy i j k j

/-- The Ricci bilinear form of a Kähler metric is the real pairing of
the Ricci form defined using its logarithmic complex density. -/
theorem IsPositiveForm.ricciFun_eq_realMetricAt (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    ricciFun g x = (realMetricAt hw.ricci x).toLinearMap₁₂ := by
  have hy : S (extChartAt J x x) ∈ (chartAt V x).target := by
    change S (euclideanModelEquiv n (chartAt V x x)) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (chartAt V x).map_source (mem_chart_source V x)
  refine (centeredChartTangentBasis (I := J) x).ext fun i ↦
    (centeredChartTangentBasis (I := J) x).ext fun k ↦ ?_
  rw [ricciFun_basis_apply, hw.chartRicciTensor_eq_chartRealMetric hg x hy,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    centeredChartTangentBasis_apply, centeredChartTangentBasis_apply,
    centeredChartTangentEquiv_symm_apply, centeredChartTangentEquiv_symm_apply]
  unfold chartRealMetric
  change realMetricPairing (hw.ricci.val (achart V x)
    (S (euclideanModelEquiv n (chartAt V x x)))) (b i) (b k) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The real soliton equation holds pointwise without a normalization
of the potential or any adjustment of the given positive scale. -/
theorem IsKahlerRicciShrinker.real_bilinear_equation [T3Space X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (x : X) (u v : TangentSpace J x) :
    ricciFun g x u v + hessFun g f x u v = a * g.inner x u v := by
  have ha := fun e z hz ↦ (hs.holomorphic e z hz).differentiableAt (by simp)
  rw [hs.positive.ricciFun_eq_realMetricAt hg,
    hs.positive.hessFun_eq_realMetricAt f hg ha,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, hg,
    realMetricAt_apply, realMetricAt_apply, realMetricAt_apply]
  let e := achart V x
  exact congrArg (fun p : ↥(closedForms n X) ↦ p.val e (e.val x) ![S u, Complex.I • S v])
    hs.equation

end LeanGeometry.Kahler
