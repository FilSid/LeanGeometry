module

import LeanGeometry.Geometry.Kahler.HorizontalParallel
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

example
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (hbar : ∀ t, wirtingerBar (fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z) (S y) t = 0)
    (u v : E) :
    let P := fun x (p : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) :=
  hw.chartRealCovDeriv_raised_of_wirtingerBar_eq_zero b e hy hbar u v

example
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (hbar : ∀ t, wirtingerBar (fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z) (S y) t = 0)
    (u v t : E) :
    fderiv ℝ (chartRealMetric b e) y u v t =
      chartRealMetric b e y (chartRealConnection w e y u v) t +
        chartRealMetric b e y v (chartRealConnection w e y u t) :=
  hw.chartRealConnection_metric_of_wirtingerBar_eq_zero b e hy hbar u v t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_raised_of_wirtingerBar_eq_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_metric_of_wirtingerBar_eq_zero
