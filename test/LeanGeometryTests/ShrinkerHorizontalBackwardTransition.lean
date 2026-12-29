module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransition
import Mathlib.Util.AssertNoSorry

/-! Transition differentials compose and preserve the Hermitian metric. -/

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

noncomputable example (e q : Chart n X) (x : X) : E →L[ℝ] E := chartRealTransition e q x

assert_no_sorry LeanGeometry.Kahler.chartRealTransition

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (v : E) :
    S (chartRealTransition e q x v) = fderiv ℂ (q.val ∘ e.val.symm) (e.val x) (S v) :=
  chartRealTransition_apply e q he hq v

assert_no_sorry LeanGeometry.Kahler.chartRealTransition_apply

example (e : Chart n X) {x : X} (he : x ∈ e.val.source) (v : E) :
    chartRealTransition e e x v = v :=
  chartRealTransition_self e he v

assert_no_sorry LeanGeometry.Kahler.chartRealTransition_self

example (e q r : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (hr : x ∈ r.val.source) (v : E) :
    chartRealTransition q r x (chartRealTransition e q x v) = chartRealTransition e r x v :=
  chartRealTransition_comp e q r he hq hr v

assert_no_sorry LeanGeometry.Kahler.chartRealTransition_comp

example (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (v : E) :
    chartRealTransition e q x (Complex.I • v) = Complex.I • chartRealTransition e q x v :=
  chartRealTransition_rotate e q he hq v

assert_no_sorry LeanGeometry.Kahler.chartRealTransition_rotate

example (w : ↥(closedForms n X)) (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (u v : E) :
    chartRealMetric w q (T (q.val x)) (chartRealTransition e q x u) (chartRealTransition e q x v) =
      chartRealMetric w e (T (e.val x)) u v :=
  chartRealMetric_transition w e q he hq u v

assert_no_sorry LeanGeometry.Kahler.chartRealMetric_transition
