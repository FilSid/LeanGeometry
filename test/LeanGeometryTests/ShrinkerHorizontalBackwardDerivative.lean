module

import LeanGeometry.Bridges.Kahler.HorizontalBackwardDerivative
import Mathlib.Util.AssertNoSorry

/-! Backward transport annihilates the antiholomorphic derivative of the normalized projection. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    wirtingerBar (fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x) z v = 0 :=
  hs.wirtingerBar_projection_eq_zero_of_limit G p hp hG hP e hz v

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.wirtingerBar_projection_eq_zero_of_limit
