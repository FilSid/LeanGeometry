module

import LeanGeometry.Geometry.Kahler.ShrinkerRealSpeed
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Bundle Manifold Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    {γ : ℝ → X} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) J γ t) :
    (deriv (f ∘ γ) t) ^ 2 ≤ hw.gradientSq f (γ t) * realMetricAt w (γ t)
      (mfderiv 𝓘(ℝ) J γ t 1) (mfderiv 𝓘(ℝ) J γ t 1) :=
  hw.deriv_comp_sq_le f hγ

variable [T3Space X] [PreconnectedSpace X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) :
    ∃ b : ℝ, (∀ x, 0 < f x + b) ∧ ∀ (γ : ℝ → X) (t : ℝ),
      MDifferentiableAt 𝓘(ℝ) J γ t →
      realMetricAt w (γ t) (mfderiv 𝓘(ℝ) J γ t 1) (mfderiv 𝓘(ℝ) J γ t 1) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b) :=
  hs.exists_positive_shift hR

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.deriv_comp_sq_le
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_positive_shift
