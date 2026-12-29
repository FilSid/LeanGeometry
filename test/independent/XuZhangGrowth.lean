module

import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierGrowth
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}
local notation "Vec" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Vec), X; ℝ⟯

variable [T3Space X] {a : ℝ} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} (hs : IsKahlerRicciShrinker w f a)

variable [SigmaCompactSpace X] [PreconnectedSpace X]
example (F u : SmoothR) {rate κ : ℝ}
    (hproper : ∀ t : ℝ, IsCompact {x : X | F x ≤ t})
    (hpos : ∀ x, 1 ≤ F x)
    (hgrad : ∀ x, hs.positive.gradientSq F x ≤ 2 * a * F x)
    (hF : ∀ x, hs.positive.driftLaplacian f F x = κ - 2 * a * F x)
    (hweight : ∀ x, hs.positive.gradientPair F u x = rate * u x)
    (heigen : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, hs.positive.gradientSq u x ≤ C * F x ^ (rate / a - 1) :=
  hs.exists_gradientSq_le_rpow_of_eigenfunction F u hproper hpos hgrad hF hweight heigen

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradientSq_le_rpow_of_eigenfunction

open MeasureTheory
omit [PreconnectedSpace X] in
example (F u : SmoothR) {A rate : ℝ} (hA : 0 ≤ A) (hsub : rate < a)
    (hproper : ∀ t : ℝ, IsCompact {x : X | F x ≤ t})
    (hgrad : ∀ x, hs.positive.gradientSq F x ≤ A * (1 + F x))
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (hL : Integrable (hs.positive.gradientSq u) (hs.positive.weightedVolume f)) :
    ∀ x, hs.positive.gradientSq u x = 0 :=
  hs.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt F u hA hsub hproper hgrad hu hL

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.gradientSq_eq_zero_of_drift_eigenfunction_rate_lt
