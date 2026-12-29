module

import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import Mathlib.Util.AssertNoSorry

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

noncomputable example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) : E → E :=
  hw.chartRealGradient u e

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    ContDiffAt ℝ ∞ (hw.chartRealGradient u e) y :=
  hw.chartRealGradient_smooth u e hy

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p : E) :
    chartRealMetric w e y (hw.chartRealGradient u e y) p =
      fderiv ℝ (u ∘ e.val.symm ∘ S) y p :=
  hw.chartRealGradient_pairing u e hy p

example (hw : IsPositiveForm w)
    (u v : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    hw.gradientPair u v (e.val.symm (S y)) =
      fderiv ℝ (u ∘ e.val.symm ∘ S) y (hw.chartRealGradient v e y) :=
  hw.gradientPair_eq_real_deriv u v e hy

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    let U := hw.chartRealGradient u e
    let g := u ∘ e.val.symm ∘ S
    chartRealMetric w e y (chartRealCovDeriv w e U y p) q =
      fderiv ℝ (fderiv ℝ g) y p q - fderiv ℝ g y (chartRealConnection w e y p q) :=
  hw.chartRealCovDeriv_gradient u e hy p q

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    let H := chartRealCovDeriv w e (hw.chartRealGradient u e) y
    chartRealMetric w e y (H p) q = chartRealMetric w e y p (H q) :=
  hw.chartRealCovDeriv_gradient_symm u e hy p q

example (hw : IsPositiveForm w)
    (f u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap =
      hw.driftLaplacian f u (e.val.symm (S y)) + hw.gradientPair f u (e.val.symm (S y)) :=
  hw.chartRealCovDeriv_gradient_trace f u e hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealGradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealGradient_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealGradient_pairing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_eq_real_deriv
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_symm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_trace
