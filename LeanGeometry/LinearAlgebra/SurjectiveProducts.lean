module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-! # Products indexed by finite surjections -/

namespace LeanGeometry

open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every surjective self-map permutes the factors. The number of such maps
is positive and independent of the entries. -/
public theorem exists_pos_sum_prod_surjective_eq_nsmul {A : Type*} [CommRing A] :
    ∃ c : ℕ, 0 < c ∧ ∀ x : I → A,
      (∑ f : I → I, if Function.Surjective f then ∏ i, x (f i) else 0) = c • ∏ i, x i := by
  let s := Finset.univ.filter (fun f : I → I ↦ Function.Surjective f)
  have hn : s.Nonempty :=
    ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ⟨i, rfl⟩⟩⟩
  refine ⟨s.card, Finset.card_pos.mpr hn, fun x ↦ ?_⟩
  rw [← Finset.sum_filter]
  exact Finset.sum_eq_card_nsmul fun _ hf ↦
    (Finset.mem_filter.mp hf).2.bijective_of_finite.prod_comp x

end LeanGeometry
