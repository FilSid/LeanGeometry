module

import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
  {w : ↥(closedForms n X)} {a : ℝ}

example {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} (h : IsKahlerRicciShrinker w f a) :
    IsCompleteMetric w ∧ 0 < a ∧ h.positive.ricci + ddC n X f = a • w ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℂ ω (h.positive.chartGradient f e) z :=
  ⟨h.complete, h.scale_pos, h.equation, h.holomorphic⟩

-- Compact Einstein metrics at any positive scale, with no volume hypothesis.
example [CompactSpace X] (hw : IsKahler w) (ha : 0 < a) :
    IsKahlerRicciShrinker w 0 a ↔ ricciForm w hw = a • w := by
  have hp : IsPositiveForm w := hw
  rw [isKahlerRicciShrinker_zero_iff hp ha, and_iff_right (isCompleteMetric_of_compact hw),
    hp.ricci_eq]

assert_no_sorry LeanGeometry.Kahler.IsCompleteMetric
assert_no_sorry LeanGeometry.Kahler.isCompleteMetric_of_compact
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker
assert_no_sorry LeanGeometry.Kahler.isKahlerRicciShrinker_zero_iff
