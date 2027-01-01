module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose

/-! # Separating a vector from a finite family by a product of shifted coordinates -/

namespace LeanGeometry

/-- Choose one shifted coordinate for each vector distinct from the base point.
An occurrence of the base point contributes the constant factor one. -/
public theorem exists_prod_shifted_coord_ne_zero {I : Type*} [Fintype I] {n : ℕ}
    (x : Fin n → ℂ) (u : I → Fin n → ℂ) :
    ∃ (a : I → Option (Fin n)) (b : I → ℂ),
      let P := fun y : Fin n → ℂ ↦ ∏ i, ((a i).elim 1 y - b i)
      P x ≠ 0 ∧ ∀ i, u i ≠ x → P (u i) = 0 := by
  have h (i : I) : ∃ (j : Option (Fin n)) (c : ℂ),
      j.elim 1 x - c ≠ 0 ∧ (u i ≠ x → j.elim 1 (u i) - c = 0) := by
    by_cases hi : u i = x
    · exact ⟨none, 0, by simp, fun hne ↦ (hne hi).elim⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    exact ⟨some j, u i j, sub_ne_zero.mpr hj.symm, fun _ ↦ sub_self _⟩
  choose a b hx hu using h
  refine ⟨a, b, ?_⟩
  intro P
  exact ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i,
    fun i hi ↦ Finset.prod_eq_zero (Finset.mem_univ i) (hu i hi)⟩

end LeanGeometry
