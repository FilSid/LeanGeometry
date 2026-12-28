module

import LeanGeometry.Geometry.Kahler.LeviTrace
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Idx" => (Fin n × Fin n × Fin 4)

example {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∃ v : Idx → V, ∀ (A : E → M) (U : Set E),
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U) →
      ∃ c : Idx → E → ℝ, (∀ k, ContDiffOn ℝ ∞ (c k) U) ∧
        ∀ x (B : M), B.IsHermitian →
          (∑ k, c k x * (star (v k) ⬝ᵥ (B *ᵥ v k)).re) = (A x * B).trace.re := by
  exact exists_trace_directions (n := n)

assert_no_sorry LeanGeometry.Kahler.exists_trace_directions
