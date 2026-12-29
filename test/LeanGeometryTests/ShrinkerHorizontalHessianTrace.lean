module

import LeanGeometry.Geometry.Kahler.HorizontalHessianTrace
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (G p : FunR) {a : ℝ} (ha : 0 < a) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hw.gradientSq G x = 2 * a * G x) (x : X) :
    hw.gradientSq p x = 2 * p x :=
  hw.gradientSq_of_scaled_limit G p ha hp hG x

example [T3Space X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (p : FunR)
    {d : ℝ} (hE : ∀ x, hs.positive.gradientSq p x = 2 * p x)
    (hL : ∀ x, hs.positive.driftLaplacian f p x = 2 * d - 2 * a * p x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let H := (chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y).toLinearMap
    LinearMap.trace ℝ E (H * H) = 2 * d :=
  hs.chartRealCovDeriv_gradient_trace_sq p hE hL e hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_of_scaled_limit
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.chartRealCovDeriv_gradient_trace_sq
