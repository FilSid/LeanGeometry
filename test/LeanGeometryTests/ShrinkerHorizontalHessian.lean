module

import LeanGeometry.Geometry.Kahler.HorizontalHessian
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T3Space X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (v : E) :
    chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
      T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v) :=
  hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG hP e hy v

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.chartRealCovDeriv_eq_projection_of_limit
