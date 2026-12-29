module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardRotation
import Mathlib.Util.AssertNoSorry

/-! The real connection preserves rotation and parallel pairings. -/

open LeanGeometry.Kahler
open KAWA Filter Complex Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (W : X → E) (e : Chart n X) {z : E} (hz : S z ∈ e.val.target) :
    chartRealField (fun x ↦ I • W x) e z = I • chartRealField W e z :=
  chartRealField_rotate W e hz

assert_no_sorry LeanGeometry.Kahler.chartRealField_rotate

example (hw : IsPositiveForm w) {W : X → E} {x : X}
    (hp : IsParallelAt w W x) : IsParallelAt w (fun y ↦ I • W y) x :=
  hp.rotate hw

assert_no_sorry LeanGeometry.Kahler.IsParallelAt.rotate

example [PreconnectedSpace X]
    (hw : IsPositiveForm w) {W Z : X → E} (hW : ∀ x, IsParallelAt w W x)
    (hZ : ∀ x, IsParallelAt w Z x) (e q : Chart n X) {x y : X}
    (hx : x ∈ e.val.source) (hy : y ∈ q.val.source) :
    chartRealMetric w e (T (e.val x)) (chartRealField W e (T (e.val x)))
      (chartRealField Z e (T (e.val x))) =
    chartRealMetric w q (T (q.val y)) (chartRealField W q (T (q.val y)))
      (chartRealField Z q (T (q.val y))) :=
  hw.chartRealMetric_eq_of_parallelAt hW hZ e q hx hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_eq_of_parallelAt
