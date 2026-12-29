module

import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlow
import Mathlib.Util.AssertNoSorry

/-! The normalized limit gradient gives one global backward flow. -/

open LeanGeometry.Kahler
open KAWA Matrix Set Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hs.positive.chartGradient p e) z) ∧
    ∃ Ψ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Ψ) ∧
      (∀ x, hs.positive.IsGradientCurveOn p (fun t ↦ Ψ t x) univ) ∧
      (∀ t x, p (Ψ t x) = Real.exp (2 * t) * p x) ∧
      (∀ x, ∃ y, Tendsto (fun t ↦ Ψ t x) atBot (𝓝 y) ∧ p y = 0) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Ψ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z) :=
  hs.exists_gradient_flow_of_limit G p hp hG hP

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradient_flow_of_limit
