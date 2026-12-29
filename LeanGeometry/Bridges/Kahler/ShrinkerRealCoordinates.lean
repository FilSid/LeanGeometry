module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealChristoffel
public import LeanGeometry.Geometry.Kahler.ShrinkerRealCurvature
public import DifferentialGeometry.Geometry.Curvature.Riemann.Defs

/-! # Comparing real curvature coefficients

The Euclidean chart formula for the Levi–Civita connection is compatible
with the centered basis in DifferentialGeometry. Differentiation of the
coefficient identity identifies the corresponding curvature components.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "EndR" => (E →L[ℝ] E)
local notation "Symb" => (E →L[ℝ] EndR)

/-- Recover the real connection from its coefficients in the DG chart basis. -/
theorem IsPositiveForm.chartRealConnection_basis (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j : Idx) :
    chartRealConnection w (achart V x) y (b j) (b i) =
      ∑ k, chartChristoffel g x i j k y • b k := by
  let e := achart V x
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [chartRealConnection_symm w e hy, hw.chartRealConnection_lower e hy,
    chartRealMetric_symm w e hy _ p, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact (chartChristoffel_pairing hg x hy i j p).symm

private theorem connection_coeff (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j l : Idx) :
    (b).coord l (chartRealConnection w (achart V x) y (b j) (b i)) =
      chartChristoffel g x i j l y := by
  rw [hw.chartRealConnection_basis hg x hy, map_sum]
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem connection_deriv_coeff (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j k l : Idx) :
    partialDeriv j (chartChristoffel g x i k l) y =
      (b).coord l (fderiv ℝ (chartRealConnection w (achart V x)) y (b j) (b k) (b i)) := by
  let L : Symb →L[ℝ] ℝ := ((b).coord l).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ E (b i)).comp (ContinuousLinearMap.apply ℝ EndR (b k)))
  have he : chartChristoffel g x i k l =ᶠ[𝓝 y] L ∘ chartRealConnection w (achart V x) := by
    filter_upwards [(S).continuous.continuousAt.eventually
      ((chartAt V x).open_target.eventually_mem hy)] with z hz
    exact (connection_coeff hw hg x hz i k l).symm
  have hd := ((hw.chartRealConnection_smooth (achart V x) hy).differentiableAt
    (by simp)).hasFDerivAt
  rw [partialDeriv, he.fderiv_eq, (L.hasFDerivAt.comp y hd).fderiv]
  rfl

private theorem connection_mul_coeff (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j k l : Idx) :
    let A := chartRealConnection w (achart V x) y
    (b).coord l (A (b j) (A (b k) (b i))) =
      ∑ m, chartChristoffel g x j m l y * chartChristoffel g x i k m y := by
  intro A
  unfold A
  rw [hw.chartRealConnection_basis hg x hy i k, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, chartRealConnection_symm w (achart V x) hy,
    connection_coeff hw hg x hy, mul_comm]

/-- DG's chart curvature component with lower indices i,j,k is the lth
component of R(eⱼ,eₖ)eᵢ in the real Kähler chart. -/
theorem IsPositiveForm.chartRiemannTensor_eq_realCurvature (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j k l : Idx) :
    chartRiemannTensor g x i j k l y =
      (b).coord l (chartRealCurvature w (achart V x) y (b j) (b k) (b i)) := by
  rw [chartRiemannTensor_def, Finset.sum_sub_distrib, chartRealCurvature_apply,
    map_sub, map_add, map_add, connection_deriv_coeff hw hg x hy,
    connection_deriv_coeff hw hg x hy, connection_mul_coeff hw hg x hy,
    connection_mul_coeff hw hg x hy]
  abel

end LeanGeometry.Kahler
