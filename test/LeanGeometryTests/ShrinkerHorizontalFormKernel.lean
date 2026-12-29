module

import LeanGeometry.Geometry.Kahler.HorizontalFormKernel
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

example (b : ↥(closedForms n X)) (e : Chart n X) (y u : E) :
    (∀ t : E, chartRealMetric b e y u t = 0) ↔
      ∀ v : V, b.val e (S y) ![S u, v] = 0 :=
  chartRealMetric_kernel_iff b e y u

example (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    chartRealMetric w e y (T (P *ᵥ S u)) v = chartRealMetric b e y u v :=
  hw.chartRealMetric_raised b e hy u v

example (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    P *ᵥ S v = 0 → chartRealMetric w e y (T (P *ᵥ S u)) v = 0 :=
  hw.chartRealMetric_raised_eq_zero_of_mulVec_eq_zero b e hy u v

example (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u : E) :
    (∀ t : E, chartRealMetric (w - b) e y u t = 0) ↔
      ((metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)) *ᵥ S u = S u :=
  hw.chartRealMetric_sub_kernel_iff b e hy u

example (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    P ^ 2 = P → ((∀ t : E, chartRealMetric (w - b) e y u t = 0) ↔ S u ∈ Set.range P.mulVec) :=
  hw.chartRealMetric_sub_kernel_iff_mem_range b e hy u

-- The alternating form itself has the claimed kernel in the original complex coordinates.
example (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u : V) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
    P ^ 2 = P → ((∀ v : V, (w - b).val e z ![u, v] = 0) ↔ u ∈ Set.range P.mulVec) := by
  have hy : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have h := hw.chartRealMetric_sub_kernel_iff_mem_range b e hy (T u)
  simp only [chartRealMetric_kernel_iff, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

assert_no_sorry LeanGeometry.Kahler.chartRealMetric_kernel_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_raised
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_raised_eq_zero_of_mulVec_eq_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_sub_kernel_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_sub_kernel_iff_mem_range
