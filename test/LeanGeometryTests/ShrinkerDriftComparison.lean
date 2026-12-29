module

import LeanGeometry.Bridges.Kahler.DriftComparison
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example
    (hw : IsPositiveForm w) (f P v : FunR) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ x, 0 < P x) (hv : ∀ x, 0 ≤ v x)
    (hD : ∀ x, M < v x → P x ^ 2 * hw.gradientSq v x ≤
      2 * v x * (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x))
    (hi : Integrable (fun x ↦ P x ^ 2 * v x) (hw.weightedVolume f))
    (χ : ℕ → FunR) (hχ : ∀ j, HasCompactSupport (χ j))
    (hχ₁ : ∀ x, ∀ᶠ j in atTop, χ j x = 1)
    (hχG : ∀ j x, hw.gradientSq (χ j) x ≤ 1 / ((j : ℝ) + 1)) :
    ∀ x, M < v x →
      (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x = 0) ∧
      hw.gradientSq v x = 0 :=
  hw.drift_and_gradientSq_eq_zero_of_weighted_comparison f P v hM hP hv hD hi χ hχ hχ₁ hχG

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.drift_and_gradientSq_eq_zero_of_weighted_comparison

omit [T2Space X] [SigmaCompactSpace X] in
example [PreconnectedSpace X] (hw : IsPositiveForm w) (v : FunR) {M : ℝ}
    (hG : ∀ x, M < v x → hw.gradientSq v x = 0)
    {x₀ : X} (h₀ : v x₀ ≤ M) (x : X) : v x ≤ M :=
  hw.le_of_gradientSq_eq_zero_above v hG h₀ x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.le_of_gradientSq_eq_zero_above
