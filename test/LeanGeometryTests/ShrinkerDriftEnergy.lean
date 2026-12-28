module

import LeanGeometry.Bridges.Kahler.DriftEnergy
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

example (hw : IsPositiveForm w)
    (f F u : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hL : Integrable (fun x ↦ u x * hw.driftLaplacian f u x) (hw.weightedVolume f))
    (hG : Integrable (fun x ↦ u x * hw.gradientPair F u x) (hw.weightedVolume f)) :
    Integrable (hw.gradientSq u) (hw.weightedVolume f) ∧
    (∫ x, hw.gradientSq u x ∂(hw.weightedVolume f)) =
      -(∫ x, u x * hw.driftLaplacian f u x ∂(hw.weightedVolume f)) := by
  exact hw.integrable_gradientSq_of_drift f F u hF hL hG

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_gradientSq_of_drift
