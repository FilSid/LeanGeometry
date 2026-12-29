module

import LeanGeometry.Bridges.Kahler.DriftComparisonBarrier
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [T2Space X] [SigmaCompactSpace X] in
example (hw : IsPositiveForm w) (f P U v : FunR) {k : ℝ}
    (hP : ∀ x, 0 < P x) (hU : ∀ x, U x = P x ^ 2 * v x)
    (hB : ∀ x, 4 * k * U x ^ 2 + hw.gradientSq U x ≤ 2 * U x * hw.driftLaplacian f U x)
    (x : X) :
    P x ^ 2 * hw.gradientSq v x + 4 * P x * v x ^ 2 * (k * P x - hw.driftLaplacian f P x) ≤
      2 * v x * (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x) :=
  hw.drift_inequality_of_sq_mul f P U v hP hU hB x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.drift_inequality_of_sq_mul

example
    (hw : IsPositiveForm w) (f F P U v : FunR) {A M k : ℝ} (hA : 0 ≤ A)
    (hF : ∀ t, IsCompact {x | F x ≤ t}) (hFG : ∀ x, hw.gradientSq F x ≤ A * (1 + F x))
    (hM : 0 ≤ M) (hP : ∀ x, 0 < P x) (hv : ∀ x, 0 ≤ v x)
    (hU : ∀ x, U x = P x ^ 2 * v x)
    (hB : ∀ x, 4 * k * U x ^ 2 + hw.gradientSq U x ≤ 2 * U x * hw.driftLaplacian f U x)
    (hLP : ∀ x, M < v x → hw.driftLaplacian f P x ≤ k * P x)
    (hi : Integrable (⇑U) (hw.weightedVolume f)) :
    ∀ x, M < v x →
      (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x = 0) ∧
      hw.gradientSq v x = 0 :=
  hw.drift_and_gradientSq_eq_zero_of_comparison_barrier f F P U v hA hF hFG hM hP hv hU hB hLP hi

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.drift_and_gradientSq_eq_zero_of_comparison_barrier
