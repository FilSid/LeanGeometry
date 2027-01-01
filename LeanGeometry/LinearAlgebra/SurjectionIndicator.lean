module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A signed sum detecting surjectivity -/

public section
namespace LeanGeometry

open scoped Classical

variable {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A]

/-- The signed sum over subsets containing the range of a finite endomap
is one if the map is surjective and zero otherwise. -/
theorem sum_neg_one_pow_card_compl_eq_ite_surjective (f : I → I) :
    (∑ s : Finset I, if ∀ i, f i ∈ s then (-1 : A) ^ sᶜ.card else 0) =
      if Function.Surjective f then 1 else 0 := by
  let g : I → A := fun i ↦ if i ∉ Set.range f then -1 else 0
  trans ∏ i, (1 + g i)
  · rw [Fintype.prod_add (fun _ ↦ (1 : A)) g]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : (∀ j ∈ sᶜ, j ∉ Set.range f) ↔ ∀ i, f i ∈ s := by
      constructor
      · intro h i
        exact Finset.notMem_compl.mp fun hi ↦ h _ hi ⟨i, rfl⟩
      · rintro h j hj ⟨i, rfl⟩
        exact Finset.mem_compl.mp hj (h i)
    simp only [Finset.prod_const_one, one_mul, g, Finset.prod_ite_zero, Finset.prod_const, hs]
  · have hg (i : I) : 1 + g i = if i ∈ Set.range f then 1 else 0 := by
      unfold g
      by_cases hi : i ∈ Set.range f
      · rw [ite_eq_right (not_not.mpr hi), ite_eq_left hi, add_zero]
      · rw [ite_eq_left hi, ite_eq_right hi, add_neg_cancel]
    have hf : (∀ i ∈ (Finset.univ : Finset I), i ∈ Set.range f) ↔ Function.Surjective f :=
      ⟨fun h i ↦ h i (Finset.mem_univ _), fun h i _ ↦ h i⟩
    simp only [hg, Finset.prod_boole, hf]

end LeanGeometry
