module

import LeanGeometry.Geometry.Kahler.MixedCofactor
import Mathlib.Util.AssertNoSorry

/-! # Rank loss and the kernel of a short projection -/

open LeanGeometry.Kahler Matrix

variable {n : ℕ}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

example (U : Fin n → V) : Matrix.of U *ᵥ cofactorVector U = 0 :=
  funext fun i ↦ dotProduct_cofactorVector U i

example (U : Fin n → V) (a : V) :
    (Matrix.of (Fin.cons a U) : Mat).det = a ⬝ᵥ cofactorVector U :=
  det_cons_cofactorVector a U

example (U : Fin n → V) (A : Mat) (h : cofactorVector U = 0) :
    mixedDet (Fin.cons A (fun i ↦ vecMulVec (star (U i)) (U i))) = 0 := by
  rw [mixedDet_cofactorVector, h]
  simp

assert_no_sorry LeanGeometry.Kahler.cofactorVector
assert_no_sorry LeanGeometry.Kahler.det_cons_cofactorVector
assert_no_sorry LeanGeometry.Kahler.dotProduct_cofactorVector
assert_no_sorry LeanGeometry.Kahler.mixedDet_cofactorVector
