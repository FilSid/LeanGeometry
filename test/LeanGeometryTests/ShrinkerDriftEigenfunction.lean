module

import LeanGeometry.Bridges.Kahler.DriftEigenfunction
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

example (hw : IsPositiveForm w) (f F u : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    {c d rate : ℝ} (hd : 0 < d)
    (hLF : ∀ x, hw.driftLaplacian f F x = c - d * F x)
    (hG : ∀ x, hw.gradientPair F u x = rate * u x)
    (hLu : ∀ x, hw.driftLaplacian f u x = -rate * u x) :
    Integrable (fun x ↦ u x ^ 2) (hw.weightedVolume f) ∧
    Integrable (fun x ↦ F x * u x ^ 2) (hw.weightedVolume f) ∧
    d * (∫ x, F x * u x ^ 2 ∂(hw.weightedVolume f)) ≤
      (c + 2 * rate) * (∫ x, u x ^ 2 ∂(hw.weightedVolume f)) ∧
    Integrable (hw.gradientSq u) (hw.weightedVolume f) ∧
    (∫ x, hw.gradientSq u x ∂(hw.weightedVolume f)) =
      rate * (∫ x, u x ^ 2 ∂(hw.weightedVolume f)) :=
  hw.integrable_sq_and_gradientSq_of_drift_eigenfunction f F u hF hd hLF hG hLu

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_sq_and_gradientSq_of_drift_eigenfunction
