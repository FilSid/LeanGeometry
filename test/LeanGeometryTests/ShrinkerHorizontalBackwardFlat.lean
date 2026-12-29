module

import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlat
import Mathlib.Util.AssertNoSorry

/-! The original chart curvature annihilates all horizontal vectors. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v b : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    chartRealCurvature w e y u v (T (P *ᵥ S b)) = 0 :=
  hs.chartRealCurvature_projection_eq_zero_of_limit G p hp hG hP e hy u v b

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.chartRealCurvature_projection_eq_zero_of_limit
