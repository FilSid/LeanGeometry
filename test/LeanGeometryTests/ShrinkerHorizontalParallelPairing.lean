module

import LeanGeometry.Geometry.Kahler.HorizontalParallelPairing
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w)
    (e : Chart n X) {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (htarget : ∀ z ∈ U, S z ∈ e.val.target) {W Z : E → E}
    (hW : ∀ z ∈ U, DifferentiableAt ℝ W z) (hZ : ∀ z ∈ U, DifferentiableAt ℝ Z z)
    (hparW : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e W z v = 0)
    (hparZ : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e Z z v = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    chartRealMetric w e x (W x) (Z x) = chartRealMetric w e y (W y) (Z y) :=
  hw.chartRealMetric_eq_of_parallel e hU hconn htarget hW hZ hparW hparZ hx hy

example (hw : IsPositiveForm w)
    (e : Chart n X) {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (htarget : ∀ z ∈ U, S z ∈ e.val.target) {W Z : E → E}
    (hW : ∀ z ∈ U, DifferentiableAt ℝ W z) (hZ : ∀ z ∈ U, DifferentiableAt ℝ Z z)
    (hparW : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e W z v = 0)
    (hparZ : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e Z z v = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (heq : W x = Z x) : W y = Z y :=
  hw.eq_of_parallel e hU hconn htarget hW hZ hparW hparZ hx hy heq

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_eq_of_parallel
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eq_of_parallel
