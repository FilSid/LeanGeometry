module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardPrimitive
import Mathlib.Util.AssertNoSorry

/-! The directional primitive has zero Hessian and its gradient pairing is intrinsic. -/

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (W : X → E) (hW : ∀ x, IsParallelAt w W x)
    (hH : ∀ (e : Chart n X) x, x ∈ e.val.source →
      let y := T (e.val x)
      chartRealCovDeriv w e (hw.chartRealGradient p e) y (chartRealField W e y) =
        chartRealField W e y) :
    ∃ s : FunR, (∀ (e : Chart n X) x, x ∈ e.val.source →
      let y := T (e.val x)
      s x = chartRealMetric w e y (hw.chartRealGradient p e y) (chartRealField W e y) ∧
        hw.chartRealGradient s e y = chartRealField W e y) ∧
      ∀ (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hw.chartRealGradient s e) y v = 0 :=
  hw.exists_parallel_primitive p W hW hH

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_parallel_primitive

example (hw : IsPositiveForm w)
    (s r : FunR) (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    let y := T (e.val x)
    hw.gradientPair s r x =
      chartRealMetric w e y (hw.chartRealGradient s e y) (hw.chartRealGradient r e y) :=
  hw.gradientPair_eq_chartRealMetric s r e hx

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_eq_chartRealMetric
