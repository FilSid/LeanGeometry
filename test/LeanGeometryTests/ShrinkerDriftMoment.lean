module

import LeanGeometry.Bridges.Kahler.DriftMoment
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
    (f F W : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t}) (hW : ∀ x, 0 ≤ W x)
    {c d : ℝ} (hd : 0 < d)
    (hL : ∀ x, W x * hw.driftLaplacian f F x + hw.gradientPair W F x ≤ (c - d * F x) * W x) :
    Integrable (⇑W) (hw.weightedVolume f) ∧
    Integrable (fun x ↦ F x * W x) (hw.weightedVolume f) ∧
    d * (∫ x, F x * W x ∂(hw.weightedVolume f)) ≤
      c * (∫ x, W x ∂(hw.weightedVolume f)) := by
  exact hw.integrable_of_linear_drift f F W hF hW hd hL

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_of_linear_drift
