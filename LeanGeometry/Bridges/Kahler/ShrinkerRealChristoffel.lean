module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Lowering the real Christoffel symbols on a complex manifold

The chart frame and inverse Gram matrix in DifferentialGeometry are
taken on the real Euclidean model. Lowering a Christoffel symbol against
any real vector recovers half the Kähler chart Koszul bracket.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel
open scoped Manifold ContDiff Topology Matrix

attribute [local instance] realEuclideanModel_manifold

private theorem contract_gram {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
    (G : F →L[ℝ] F →L[ℝ] ℝ) {A B : Matrix ι ι ℝ} (h : A * B = 1)
    (hg : ∀ i k, G (b i) (b k) = A i k) (L : F →L[ℝ] ℝ) (p : F) :
    ∑ k, 1 / 2 * (∑ l, B k l * L (b l)) * G p (b k) = 1 / 2 * L p := by
  let q := fun i ↦ L (b i)
  let D : F →L[ℝ] ℝ := ∑ k, (B *ᵥ q) k • G.flip (b k)
  have he : D.toLinearMap = L.toLinearMap := by
    refine b.ext fun i ↦ ?_
    change D (b i) = L (b i)
    have hv : A *ᵥ (B *ᵥ q) = q := by
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    rw [show L (b i) = (A *ᵥ (B *ᵥ q)) i from (congrFun hv i).symm]
    simp only [D, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, hg]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [show L p = D p from (DFunLike.congr_fun he p).symm]
  simp only [D, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, mul_assoc]
  rw [Finset.mul_sum]
  rfl

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "Idx" => Fin (Module.finrank ℝ E)

theorem chartGramOnE_eq_realMetric {g : SmoothRiemannianMetric J X}
    (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j : Idx) :
    chartGramOnE g x i j y = chartRealMetric w (achart V x) y (b i) (b j) := by
  rw [chartGramOnE_def, chartGramMatrix_apply, hg, chartBasisVecFiber, chartBasisVecFiber]
  have h := realMetricAt_chart w ((chartAt V x).map_target hy) (b i) (b j)
  rw [(chartAt V x).right_inv hy] at h
  exact h

private theorem partial_gram {g : SmoothRiemannianMetric J X}
    (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (p i j : Idx) :
    partialDeriv p (chartGramOnE g x i j) y =
      fderiv ℝ (chartRealMetric w (achart V x)) y (b p) (b i) (b j) := by
  have he : chartGramOnE g x i j =ᶠ[𝓝 y] fun z ↦
      chartRealMetric w (achart V x) z (b i) (b j) := by
    filter_upwards [(S).continuous.continuousAt.eventually
      ((chartAt V x).open_target.eventually_mem hy)] with z hz
    exact chartGramOnE_eq_realMetric hg x hz i j
  have hd := ((chartRealMetric_smooth w (achart V x) hy).differentiableAt (by simp)).hasFDerivAt
  rw [partialDeriv, he.fderiv_eq, ((hd.clm_apply (hasFDerivAt_const (b i) y)).clm_apply
    (hasFDerivAt_const (b j) y)).fderiv]
  simp

/-- In a Euclidean chart the DG Christoffel sum paired with p is
half the Koszul bracket on the real Kähler metric. -/
theorem chartChristoffel_pairing {g : SmoothRiemannianMetric J X}
    (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j : Idx) (p : E) :
    ∑ k, chartChristoffel g x i j k y * chartRealMetric w (achart V x) y p (b k) =
      1 / 2 * chartKoszul w (achart V x) y (b i) (b j) p := by
  have hx : (extChartAt J x).symm y ∈
      (trivializationAt E (TangentSpace J) x).baseSet := (chartAt V x).map_target hy
  have hi := chartGramMatrix_mul_chartInvGramMatrix g x hx
  have h := contract_gram b (chartRealMetric w (achart V x) y) hi
    (fun i j ↦ (chartGramOnE_eq_realMetric hg x hy i j).symm)
    (chartKoszul w (achart V x) y (b i) (b j)) p
  simp only [chartChristoffel, partial_gram hg x hy, chartKoszul_apply] at h ⊢
  exact h

end LeanGeometry.Kahler
