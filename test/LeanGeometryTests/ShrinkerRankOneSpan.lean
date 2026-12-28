module

import LeanGeometry.Geometry.Kahler.RankOneSpan
import Mathlib.Util.AssertNoSorry

/-! # Spanning a mixed determinant test with a free first slot -/

open LeanGeometry.Kahler Matrix

variable {n : ℕ} {X : Type*}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

example (A : X → Mat) (L R : (X → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ u : Fin n → V,
      L (fun x ↦ mixedDet (Fin.cons (A x) (fun i ↦ vecMulVec (star (u i)) (u i)))) =
      R (fun x ↦ mixedDet (Fin.cons (A x) (fun i ↦ vecMulVec (star (u i)) (u i)))))
    (B : Fin n → Mat) :
    L (fun x ↦ mixedDet (Fin.cons (A x) B)) = R (fun x ↦ mixedDet (Fin.cons (A x) B)) := by
  let T : (Fin n → Mat) →ₘₗ[ℂ] (X → ℂ) := MultilinearMap.pi fun x ↦ mixedDet.curryLeft (A x)
  exact linearMap_eq_of_rank_one T L R h B

assert_no_sorry LeanGeometry.Kahler.mem_span_vecMulVec_star_self
assert_no_sorry LeanGeometry.Kahler.multilinear_mem_span_rank_one
assert_no_sorry LeanGeometry.Kahler.linearMap_eq_of_rank_one
