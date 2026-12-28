module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealChristoffel
public import DifferentialGeometry.Geometry.Operator.Hessian.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Identification of the real and complex Hessians

For a holomorphic gradient, the Riemannian Hessian in DifferentialGeometry
coincides with the real bilinear form of ddᶜ in KAWA. Both constructions
use the same potential and the same Riemannian metric.
-/

public section
namespace LeanGeometry.Kahler

open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem partial_real (hw : IsPositiveForm w) (f : FunR) (x : X)
    {y : E} (hy : S y ∈ (chartAt V x).target) (k : Fin (Module.finrank ℝ E)) :
    partialDeriv k (scalarOnE (I := J) x f) y =
      chartRealMetric w (achart V x) y (T (hw.chartGradient f (achart V x) (S y))) (b k) := by
  let e := achart V x
  change fderiv ℝ ((f ∘ (chartAt V x).symm) ∘ S) y (b k) = _
  rw [ContinuousLinearEquiv.comp_right_fderiv, chartRealMetric, realMetricPairing_apply,
    ContinuousLinearEquiv.symm_apply_apply, hw.chartGradient_pairing f e hy]
  rfl

private theorem iterated_real (f : FunR) (x : X)
    {y : E} (hy : S y ∈ (chartAt V x).target) (i j : Fin (Module.finrank ℝ E)) :
    chartIteratedPartialDeriv (I := J) x f i j y =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt V x).symm ∘ S)) y (b i) (b j) := by
  let p := f ∘ (chartAt V x).symm ∘ S
  have hp : ContDiffAt ℝ ∞ p y :=
    (smooth_in_chart f (achart V x) hy).comp y (S).contDiff.contDiffAt
  have hd := ((hp.fderiv_right (m := 1) (by simp)).differentiableAt_one).hasFDerivAt
  change fderiv ℝ (fun z ↦ fderiv ℝ p z (b j)) y (b i) = fderiv ℝ (fderiv ℝ p) y (b i) (b j)
  rw [(hd.clm_apply (hasFDerivAt_const (b j) y)).fderiv]
  simp

/-- Identification of the real Riemannian Hessian of a potential
whose real gradient is holomorphic with the pairing of ddᶜf. -/
theorem IsPositiveForm.hessFun_eq_realMetricAt (hw : IsPositiveForm w) (f : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (x : X) :
    hessFun g f x = (realMetricAt (ddC n X f) x).toLinearMap₁₂ := by
  let e := achart V x
  let y := extChartAt J x x
  have hy : S y ∈ (chartAt V x).target := by
    change S (T (chartAt V x x)) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (chartAt V x).map_source (mem_chart_source V x)
  refine (centeredChartTangentBasis (I := J) x).ext fun i ↦
    (centeredChartTangentBasis (I := J) x).ext fun j ↦ ?_
  rw [hessFun_basis_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    centeredChartTangentBasis_apply, centeredChartTangentBasis_apply,
    centeredChartTangentEquiv_symm_apply, centeredChartTangentEquiv_symm_apply,
    chartHessianTensor_def, iterated_real f x hy]
  change fderiv ℝ (fderiv ℝ (f ∘ e.val.symm ∘ S)) y (b i) (b j) -
    (∑ k, Connection.ChartBridge.Christoffel.chartChristoffel g x i j k y *
      partialDeriv k (scalarOnE (I := J) x f) y) =
      chartRealMetric (ddC n X f) e y (b i) (b j)
  simp only [partial_real hw f x hy]
  rw [chartChristoffel_pairing hg x hy]
  have h := hw.hessian_sub_koszul f e hy (ha e _ hy) (b i) (b j)
  exact h

end LeanGeometry.Kahler
