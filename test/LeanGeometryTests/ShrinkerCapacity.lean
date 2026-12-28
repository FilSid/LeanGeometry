module

import LeanGeometry.Bridges.Kahler.ConeCapacity
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
private local instance : MeasurableSpace X := borel X

example (hw : IsPositiveForm w) (f ℓ : FunR)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    (hk : ∀ b a : ℝ, IsCompact {x | f x ≤ b ∧ a ≤ ℓ x})
    {C : ℝ} (hC : 0 ≤ C) (hdr : ∀ x, -C ≤ hw.driftLaplacian f ℓ x)
    (hp : ∀ x, |hw.gradientPair f ℓ x| ≤ C) :
    hw.HasSublevelCutoffs f :=
  hw.hasSublevelCutoffs_of_log f ℓ hm hG hk hC hdr hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasSublevelCutoffs_of_log
