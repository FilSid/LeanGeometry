module

import LeanGeometry.Geometry.Kahler.MixedDet
import Mathlib.Util.AssertNoSorry

/-! # Mixed volumes and constant factors in degrees zero and one -/

open LeanGeometry.Kahler KAWA Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example (A : Fin n → Mat) (σ : Equiv.Perm (Fin n)) :
    mixedDet (fun i ↦ ((A ∘ σ) i)ᵀ) = topWedgeCoeff A / n.factorial := by
  rw [mixedDet_transpose (A ∘ σ), mixedDet_perm, mixedDet_apply]

example (A : Fin n → Mat) (k : Fin n) (B C : Mat) :
    mixedDet (Function.update A k (B + C)) =
      mixedDet (Function.update A k B) + mixedDet (Function.update A k C) :=
  mixedDet.map_update_add A k B C

example (A : Matrix (Fin 0) (Fin 0) ℂ) : mixedDet (fun _ : Fin 0 ↦ A) = 1 := by
  rw [mixedDet_const, det_isEmpty]

example (A : Matrix (Fin 1) (Fin 1) ℂ) : mixedDet (fun _ : Fin 1 ↦ A) = A 0 0 := by
  rw [mixedDet_const, det_fin_one]

example (k : Fin n) (A : Mat) :
    (n : ℂ) * mixedDet (fun i ↦ if i = k then A else 1) = A.trace := by
  simpa using mixedDet_one_slot k A 1 (by simp)

example (U V : Mat) :
    mixedDet (fun i ↦ vecMulVec (U i) (V i)) = U.det * V.det / n.factorial :=
  mixedDet_vecMulVec U V

example : mixedDet (fun i ↦ vecMulVec (star ((1 : Mat) i)) ((1 : Mat) i)) =
    (n.factorial : ℂ)⁻¹ := by
  rw [mixedDet_rank_one]
  simp

assert_no_sorry LeanGeometry.Kahler.mixedDet
assert_no_sorry LeanGeometry.Kahler.mixedDet_apply
assert_no_sorry LeanGeometry.Kahler.mixedDet_perm
assert_no_sorry LeanGeometry.Kahler.mixedDet_transpose
assert_no_sorry LeanGeometry.Kahler.mixedDet_const
assert_no_sorry LeanGeometry.Kahler.mixedDet_one_slot
assert_no_sorry LeanGeometry.Kahler.mixedDet_vecMulVec
assert_no_sorry LeanGeometry.Kahler.mixedDet_rank_one
