module

import LeanGeometry.Geometry.Kahler.LeviSymbol
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped RealInnerProductSpace ComplexOrder

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

example {A : M} (ha : A.PosDef) (v : ι → V) (c : ι → ℝ)
    (ht : ∀ B : M, B.IsHermitian →
      (∑ i, c i * (star (v i) ⬝ᵥ (B *ᵥ v i)).re) = (A * B).trace.re)
    {ξ : E} (hξ : ξ ≠ 0) :
    0 < ∑ i, c i * (⟪q (v i), ξ⟫ ^ 2 + ⟪I • q (v i), ξ⟫ ^ 2) := by
  exact levi_symbol_pos ha v c ht hξ

assert_no_sorry LeanGeometry.Kahler.levi_symbol_pos
