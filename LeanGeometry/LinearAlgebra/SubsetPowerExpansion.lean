module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Expansion of a power of a partial sum over a finite index set -/

namespace LeanGeometry

open scoped Classical

/-- The power expansion counts each choice of an index in the subset for
every factor, including choices with repeated values. -/
public theorem sum_pow_card_eq_sum_prod_ite_mem {I A : Type*}
    [Fintype I] [DecidableEq I] [CommRing A] (x : I → A) (s : Finset I) :
    (∑ j ∈ s, x j) ^ Fintype.card I =
      ∑ f : I → I, if ∀ i, f i ∈ s then ∏ i, x (f i) else 0 := by
  rw [← Fintype.sum_ite_mem s x, ← Finset.card_univ, ← Finset.prod_const,
    Fintype.prod_sum (κ := fun _ : I ↦ I) (fun _ j ↦ if j ∈ s then x j else 0)]
  exact Finset.sum_congr rfl fun f _ ↦ Fintype.prod_ite_zero
    (p := fun i ↦ f i ∈ s) (f := fun i ↦ x (f i))

end LeanGeometry
