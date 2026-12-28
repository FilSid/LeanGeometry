module

import LeanGeometry.Bridges.Kahler.LeviCoordinates
import Mathlib.Util.AssertNoSorry

/-! Test the same closed form on complex lines with arbitrary directions,
then recover the full alternating form. -/

open LeanGeometry.Kahler KAWA Complex
open scoped ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {f : V → ℝ} (hf : ContDiffAt ℝ 2 f z) :
    localDDC f z = w.val e z ↔
    ∀ v : V, weakLevi (f ∘ (euclideanModelEquiv n).symm) (euclideanModelEquiv n v)
      (euclideanModelEquiv n z) = w.val e z ![v,I • v] := by
  refine ⟨fun h v ↦ ?_,localDDC_eq_of_weakLevi w e hz hf⟩
  rw [weakLevi_coordinates hf,h]

assert_no_sorry LeanGeometry.Kahler.weakLevi_coordinates
assert_no_sorry LeanGeometry.Kahler.localDDC_eq_of_weakLevi
