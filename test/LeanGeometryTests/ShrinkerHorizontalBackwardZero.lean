module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardZero
import Mathlib.Util.AssertNoSorry

/-! Smooth index raising and antiholomorphic derivative at zeros. -/

open LeanGeometry.Kahler
open KAWA Matrix Complex Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y) z :=
  hw.contDiffAt_inverse_mul_metricMatrix b e hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffAt_inverse_mul_metricMatrix

example (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (h₀ : hw.gradientSq p (e.val.symm z) = 0)
    (ha : ∀ x ∈ e.val.target, ContDiffAt ℂ ω (hw.chartGradient p e) x)
    (hH : ∀ y : E, S y ∈ e.val.target → ∀ u,
      chartRealCovDeriv w e (hw.chartRealGradient p e) y u =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S u))
    (v : V) :
    wirtingerBar (fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x) z v = 0 :=
  hw.wirtingerBar_projection_eq_zero_of_gradientSq_zero p e hz h₀ ha hH v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.wirtingerBar_projection_eq_zero_of_gradientSq_zero
