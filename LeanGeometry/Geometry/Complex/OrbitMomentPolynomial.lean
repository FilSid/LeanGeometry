module

public import LeanGeometry.Geometry.Complex.OrbitMoments
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Pi

/-! # Polynomial coordinates of the orbit moment map -/

public section
namespace LeanGeometry

open MvPolynomial

variable {H : Type*} [Group H] {n : ℕ} (ρ : ContRepresentation ℂ H (Fin n → ℂ))

/-- The linear polynomial giving the coordinate indexed by `j` after applying `g`. -/
@[expose] noncomputable def orbitLinearCoord (g : H) (j : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ k : Fin n, X k * C (ρ g (Pi.single k 1) j)

@[simp] theorem aeval_orbitLinearCoord (g : H) (j : Fin n) (z : Fin n → ℂ) :
    aeval z (orbitLinearCoord ρ g j) = ρ g z j := by
  conv_rhs => rw [pi_eq_sum_univ' z]
  simp only [orbitLinearCoord, map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

@[simp] theorem orbitLinearCoord_one (j : Fin n) :
    orbitLinearCoord ρ 1 j = X j := by
  rw [orbitLinearCoord, map_one]
  change ∑ k : Fin n, X k * C ((Pi.single k 1 : Fin n → ℂ) j) = X j
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  intro k _ hk
  rw [Pi.single_eq_of_ne hk.symm, map_zero, mul_zero]

variable [Fintype H]

/-- The sum over the group of the products of the indicated coordinates.
Each missing coordinate contributes one. -/
@[expose] noncomputable def orbitMomentPolynomial (a : H ⊕ H → Option (Fin n)) :
    MvPolynomial (Fin n) ℂ :=
  ∑ g : H, ∏ i, (a i).elim 1 (orbitLinearCoord ρ g)

@[simp] theorem aeval_orbitMomentPolynomial (a : H ⊕ H → Option (Fin n)) (z : Fin n → ℂ) :
    aeval z (orbitMomentPolynomial ρ a) = orbitMoments ρ z a := by
  rw [orbitMomentPolynomial, orbitMoments, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases a i with
  | none => exact map_one _
  | some j => exact aeval_orbitLinearCoord ρ g j z

end LeanGeometry
