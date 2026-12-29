module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardField
import Mathlib.Util.AssertNoSorry

/-! Parallelism is local and chart field coordinates preserve the original metric. -/

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

noncomputable example (W : X → E) (e : Chart n X) (y : E) : E := chartRealField W e y

assert_no_sorry LeanGeometry.Kahler.chartRealField

example (W : X → E) (x : X) : Prop := IsParallelAt w W x

assert_no_sorry LeanGeometry.Kahler.IsParallelAt

example (W : X → E) (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    chartRealField W e (T (e.val x)) = chartRealTransition (achart V x) e x (W x) :=
  chartRealField_apply W e he

assert_no_sorry LeanGeometry.Kahler.chartRealField_apply

example {W Z : X → E} {x : X}
    (hW : IsParallelAt w W x) (h : Z =ᶠ[𝓝 x] W) : IsParallelAt w Z x :=
  hW.congr h

assert_no_sorry LeanGeometry.Kahler.IsParallelAt.congr

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (w : ↥(closedForms n X)) (W Z : X → E)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    chartRealMetric w e (T (e.val x)) (chartRealField W e (T (e.val x)))
      (chartRealField Z e (T (e.val x))) = realMetricAt w x (W x) (Z x) :=
  chartRealMetric_chartRealField w W Z e he

assert_no_sorry LeanGeometry.Kahler.chartRealMetric_chartRealField
