module

import LeanGeometry.Geometry.Kahler.ShrinkerRealConnection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    fderiv ℝ (chartRealMetric w e) y u v p =
      chartRealMetric w e y (chartRealConnection w e y u v) p +
      chartRealMetric w e y v (chartRealConnection w e y u p) :=
  hw.chartRealConnection_metric e hy u v p

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    chartRealConnection w e y u (I • v) = I • chartRealConnection w e y u v :=
  hw.chartRealConnection_rotate e hy u v

example (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p : E) :
    LinearMap.trace ℝ E (chartRealConnection w e y p).toLinearMap =
      fderiv ℝ (fun z ↦ Real.log (metricMatrix w e z).det.re) (S y) (S p) :=
  hw.chartRealConnection_trace e hy p

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_invertible
assert_no_sorry LeanGeometry.Kahler.chartRealConnection
assert_no_sorry LeanGeometry.Kahler.chartRealConnection_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_lower
assert_no_sorry LeanGeometry.Kahler.fderiv_chartRealMetric_symm
assert_no_sorry LeanGeometry.Kahler.chartRealConnection_symm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_metric
assert_no_sorry LeanGeometry.Kahler.chartRealMetric_rotate
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_rotate
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_trace
