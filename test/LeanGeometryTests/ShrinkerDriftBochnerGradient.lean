module

import LeanGeometry.Geometry.Kahler.DriftBochnerGradient
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (u v : FunR) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (hw.gradientPair u v) :=
  hw.gradientPair_contMDiff u v

example (hw : IsPositiveForm w) (u : FunR) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (hw.gradientSq u) :=
  hw.gradientSq_contMDiff u

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    hw.gradientSq u (e.val.symm (S y)) =
      chartRealMetric w e y (hw.chartRealGradient u e y) (hw.chartRealGradient u e y) :=
  hw.gradientSq_eq_chartRealMetric u e hy

example (hw : IsPositiveForm w) (u v : FunR)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p : E) :
    let U := hw.chartRealGradient u e
    let W := hw.chartRealGradient v e
    fderiv ℝ (hw.gradientPair u v ∘ e.val.symm ∘ S) y p =
      chartRealMetric w e y (chartRealCovDeriv w e U y p) (W y) +
        chartRealMetric w e y (U y) (chartRealCovDeriv w e W y p) :=
  hw.fderiv_gradientPair u v e hy p

example (hw : IsPositiveForm w)
    (u U : FunR) (hU : ∀ x, U x = hw.gradientSq u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let W := hw.chartRealGradient u e
    hw.chartRealGradient U e y = (2 : ℝ) • chartRealCovDeriv w e W y (W y) :=
  hw.chartRealGradient_gradientSq u U hU e hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_contMDiff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_contMDiff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_eq_chartRealMetric
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_gradientPair
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealGradient_gradientSq
