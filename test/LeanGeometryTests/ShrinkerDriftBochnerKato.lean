module

import LeanGeometry.Geometry.Kahler.DriftBochnerKato
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (H : E →L[ℝ] E)
    (hs : ∀ p q : E, chartRealMetric w e y (H p) q = chartRealMetric w e y p (H q))
    (v : E) :
    chartRealMetric w e y (H v) (H v) ≤ chartRealMetric w e y v v *
      LinearMap.trace ℝ E (H.toLinearMap * H.toLinearMap) :=
  hw.chartRealMetric_apply_le_trace_sq e hy H hs v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_apply_le_trace_sq
