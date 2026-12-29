module

import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierGrowth
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [PreconnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F u : FunR)
    {κ rate : ℝ} (hF : ∀ t, IsCompact {x | F x ≤ t}) (hF₁ : ∀ x, 1 ≤ F x)
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ 2 * a * F x)
    (hLF : ∀ x, hs.positive.driftLaplacian f F x = κ - 2 * a * F x)
    (hG : ∀ x, hs.positive.gradientPair F u x = rate * u x)
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, hs.positive.gradientSq u x ≤ C * F x ^ (rate / a - 1) :=
  hs.exists_gradientSq_le_rpow_of_eigenfunction F u hF hF₁ hFG hLF hG hu

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradientSq_le_rpow_of_eigenfunction

example
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F u : FunR)
    {A rate : ℝ} (hA : 0 ≤ A) (hrate : rate < a)
    (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ A * (1 + F x))
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (hi : Integrable (hs.positive.gradientSq u) (hs.positive.weightedVolume f))
    (x : X) : hs.positive.gradientSq u x = 0 :=
  hs.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt F u hA hrate hF hFG hu hi x

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt
