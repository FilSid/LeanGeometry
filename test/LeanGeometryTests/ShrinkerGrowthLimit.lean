module

import LeanGeometry.Bridges.Kahler.ShrinkerGrowthLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter Set Real
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hΦ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {G : X → ℝ} (hG : Continuous G)
    (hlim : TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop) :
    ∃ c : ℝ, (∀ x, 1 ≤ f x + c) ∧ (∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + c)) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c)) G atTop ∧
      (∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ f x + c → |G x / (f x + c) - 1| ≤ ε) ∧ IsProperMap G :=
  hs.growth_of_rescaled_limit hR Φ hΦ hreg hG hlim

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.growth_of_rescaled_limit
