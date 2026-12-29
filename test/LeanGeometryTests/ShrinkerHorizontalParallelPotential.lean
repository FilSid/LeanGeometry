module

import LeanGeometry.Geometry.Kahler.HorizontalParallelPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (hsq : ∀ x, hw.gradientSq p x = 2 * p x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (U : Fin d → E)
    (hex : ∀ v, chartRealCovDeriv w e (hw.chartRealGradient p e) y v = v →
      v = ∑ i, (chartRealMetric w e y v (U i) • U i +
        chartRealMetric w e y v (I • U i) • (I • U i)))
    (s r : Fin d → ℝ)
    (hs : ∀ i, s i = chartRealMetric w e y (hw.chartRealGradient p e y) (U i))
    (hr : ∀ i, r i = chartRealMetric w e y (hw.chartRealGradient p e y) (I • U i)) :
    2 * p (e.val.symm (S y)) = ∑ i, ‖(s i : ℂ) + I * (r i : ℂ)‖ ^ 2 :=
  hw.potential_eq_sum_norm_sq_of_frame p hsq e hy U hex s r hs hr

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.potential_eq_sum_norm_sq_of_frame
