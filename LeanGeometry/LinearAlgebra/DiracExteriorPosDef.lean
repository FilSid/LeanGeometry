module

public import LeanGeometry.LinearAlgebra.DiracExterior
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Exterior powers of Hermitian metrics

The exterior representation preserves positivity, including on the scalar
summand. A Gram factorization lifts to a Gram factorization on all degrees.
-/

public section
namespace LeanGeometry.Exterior

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}

theorem lift_isUnit {A : M n} (hA : IsUnit A) : IsUnit (lift A) := by
  obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hA
  exact isUnit_iff_exists_inv.mpr ⟨lift B, by rw [← lift_mul, hB, lift_one]⟩

theorem lift_inv {A : M n} (hA : IsUnit A) : lift A⁻¹ = (lift A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← lift_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), lift_one]

theorem lift_posSemidef {A : M n} (hA : A.PosSemidef) : (lift A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, lift_mul, lift_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem lift_posDef {A : M n} (hA : A.PosDef) : (lift A).PosDef :=
  (lift_posSemidef hA.posSemidef).posDef_iff_isUnit.mpr (lift_isUnit hA.isUnit)

end LeanGeometry.Exterior
end
