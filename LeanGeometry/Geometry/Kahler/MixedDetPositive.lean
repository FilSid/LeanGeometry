module

public import LeanGeometry.Geometry.Kahler.MixedDet
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Positivity of the mixed determinant

Decompose each positive semidefinite matrix into positive rank-one
matrices. Multilinearity gives a sum of squared complex Jacobians divided
by the common factorial, even if some of the matrices are singular.
-/

public section
namespace LeanGeometry.Kahler

open Matrix
open scoped ComplexOrder

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The mixed determinant of positive semidefinite matrices is real and
nonnegative, with no invertibility assumption on any of the factors. -/
theorem mixedDet_nonneg {A : Fin n → Mat} (h : ∀ i, (A i).PosSemidef) :
    0 ≤ mixedDet A := by
  choose m v hv using fun i ↦ posSemidef_iff_eq_sum_vecMulVec.mp (h i)
  rw [funext hv, MultilinearMap.map_sum]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  let B : Mat := Matrix.of fun i ↦ star (v i (r i))
  have hr := mixedDet_rank_one B
  have he (i : Fin n) : B i = star (v i (r i)) := rfl
  simp only [he, star_star] at hr
  rw [hr, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.zero_le_real]
  exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

end LeanGeometry.Kahler
