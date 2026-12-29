module

import LeanGeometry.Bridges.Kahler.DriftComparisonCutoff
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

example
    (hw : IsPositiveForm w) (f F P v : FunR) {A M : ℝ} (hA : 0 ≤ A)
    (hF : ∀ t, IsCompact {x | F x ≤ t}) (hFG : ∀ x, hw.gradientSq F x ≤ A * (1 + F x))
    (hM : 0 ≤ M) (hP : ∀ x, 0 < P x) (hv : ∀ x, 0 ≤ v x)
    (hD : ∀ x, M < v x → P x ^ 2 * hw.gradientSq v x ≤
      2 * v x * (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x))
    (hi : Integrable (fun x ↦ P x ^ 2 * v x) (hw.weightedVolume f)) :
    ∀ x, M < v x →
      (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x = 0) ∧
      hw.gradientSq v x = 0 :=
  hw.drift_and_gradientSq_eq_zero_of_sublevel_comparison f F P v hA hF hFG hM hP hv hD hi

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.drift_and_gradientSq_eq_zero_of_sublevel_comparison
