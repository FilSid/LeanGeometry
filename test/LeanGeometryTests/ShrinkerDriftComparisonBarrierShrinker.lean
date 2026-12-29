module

import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierShrinker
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
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (F P u : FunR)
    {A M rate : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hFG : ∀ x, hs.positive.gradientSq F x ≤ A * (1 + F x))
    (hP : ∀ x, 0 < P x)
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (hi : Integrable (hs.positive.gradientSq u) (hs.positive.weightedVolume f))
    (hLP : ∀ x, M * P x ^ 2 < hs.positive.gradientSq u x →
      hs.positive.driftLaplacian f P x ≤ (a - rate) * P x)
    {x₀ : X} (h₀ : hs.positive.gradientSq u x₀ ≤ M * P x₀ ^ 2) :
    ∀ x, hs.positive.gradientSq u x ≤ M * P x ^ 2 :=
  hs.gradientSq_le_of_eigenfunction_barrier F P u hA hM hF hFG hP hu hi hLP h₀

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.gradientSq_le_of_eigenfunction_barrier
