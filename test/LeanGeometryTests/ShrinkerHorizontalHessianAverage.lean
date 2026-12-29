module

import LeanGeometry.Geometry.Kahler.HorizontalHessianAverage
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let H := chartRealCovDeriv w e (hw.chartRealGradient p e) y
    chartRealMetric w e y (H u) v + chartRealMetric w e y (H (I • u)) (I • v) =
      2 * chartRealMetric (ddC n X p) e y u v :=
  hw.chartRealCovDeriv_gradient_average p e hy u v

example (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (P : E →L[ℝ] E)
    (hP : ∀ v, P (P v) = P v)
    (hmetric : ∀ u v, chartRealMetric w e y (P u) v = chartRealMetric (ddC n X p) e y u v)
    (ht : let H := (chartRealCovDeriv w e (hw.chartRealGradient p e) y).toLinearMap
          LinearMap.trace ℝ E (H * H) = LinearMap.trace ℝ E H) (v : E) :
    chartRealCovDeriv w e (hw.chartRealGradient p e) y v = P v :=
  hw.chartRealCovDeriv_gradient_eq_of_trace p e hy P hP hmetric ht v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_average
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_of_trace
