module

import LeanGeometry.Geometry.Kahler.RicciMoments
import Mathlib.Util.AssertNoSorry

/-! Two steps of the trace recurrence suffice for the Ricci sign. -/

open LeanGeometry.Kahler Matrix
open scoped ComplexOrder

example {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.IsHermitian) {a : ℝ} (ha : 0 < a)
    (hrec : ∀ k : ℕ, 2 ≤ k →
      ((A⁻¹ * B) ^ (k + 1)).trace = (a : ℂ) * ((A⁻¹ * B) ^ k).trace) :
    (A⁻¹ * B) ^ 2 = (a : ℂ) • (A⁻¹ * B) ∧ B.PosSemidef :=
  posSemidef_of_trace_moments hA hB ha (hrec 2 le_rfl) (hrec 3 (by decide))

assert_no_sorry LeanGeometry.Kahler.posSemidef_of_trace_moments
