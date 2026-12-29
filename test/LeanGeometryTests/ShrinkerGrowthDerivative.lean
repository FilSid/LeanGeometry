module

import LeanGeometry.Bridges.Kahler.ShrinkerGrowthDerivative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Bundle Manifold Filter Set Real
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
variable [T3Space X]

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hΦ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {γ : ℝ → X} {t T R : ℝ} (ht : 0 < t) (htR : t ≤ R) (hT : 0 ≤ T)
    (hγ : MDifferentiableAt 𝓘(ℝ) J γ t)
    (hu : realMetricAt w (γ t) (mfderiv 𝓘(ℝ) J γ t 1) (mfderiv 𝓘(ℝ) J γ t 1) = 1) :
    let P (x : X) := f x + b
    let F (s : ℝ) (x : X) := exp (-2 * a * s) * P (Φ s x)
    let s (u : ℝ) := T + log (R / u) / a
    ∃ p d : ℝ, HasDerivAt (P ∘ γ) p t ∧ HasDerivAt (fun u ↦ F (s u) (γ u)) d t ∧
      (d - 2 * F (s t) (γ t) / t) ^ 2 ≤
        2 * a * P (γ t) * (1 + 2 * P (γ t) / (a * t ^ 2) - 2 * p / (a * t)) :=
  hs.rescaled_potential_radial_bound hR hen Φ hΦ hreg ht htR hT hγ hu

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.rescaled_potential_radial_bound
