module

import LeanGeometry.Bridges.Kahler.ExteriorDrift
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
    (f F W p : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    {v : X → ℝ} (hv : Continuous v) {M : ℝ}
    (hH : ∀ x, M ≤ F x → |v x| ≤ -(W x * hw.driftLaplacian f p x +
      hw.gradientPair W p x))
    (hG : ∀ x, M ≤ F x → 0 ≤ W x * hw.gradientPair F p x) :
    Integrable v (hw.weightedVolume f) ∧
    Integrable (fun x ↦ -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x))
      (hw.weightedVolume f) ∧
    (∫ x, -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)
      ∂(hw.weightedVolume f)) ≤ 0 := by
  exact hw.integrable_of_exterior_drift_bound f F W p hF hv hH hG

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_of_exterior_drift_bound
