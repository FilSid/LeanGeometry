module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.CharZero

/-! # Separation of finite families by sums -/

namespace LeanGeometry

/-- A function supported at a point of the first family on the union of the
two ranges separates the sums when the point is absent from the second family
and the value there is nonzero. Every occurrence in the first family counts. -/
public theorem sum_ne_sum_of_mem_range_of_notMem_range {H X : Type*} [Fintype H]
    (u v : H → X) (x : X) (P : X → ℂ) (hu : x ∈ Set.range u) (hv : x ∉ Set.range v)
    (hx : P x ≠ 0) (hPu : ∀ i, u i ≠ x → P (u i) = 0)
    (hPv : ∀ i, v i ≠ x → P (v i) = 0) :
    (∑ h, P (u h)) ≠ ∑ h, P (v h) := by
  classical
  let s := Finset.univ.filter fun h ↦ u h = x
  have hn : s.Nonempty := by
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have he : (∑ h, P (u h)) = s.card • P x := by
    calc
      _ = ∑ h ∈ s, P (u h) := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi h ↦
          hPu i fun hi' ↦ h (Finset.mem_filter.mpr ⟨hi, hi'⟩)
      _ = _ := Finset.sum_eq_card_nsmul fun _ hi ↦ congrArg P (Finset.mem_filter.mp hi).2
  have hz : (∑ h, P (v h)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hPv i fun hi ↦ hv ⟨i, hi⟩
  rw [he, hz, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne') hx

end LeanGeometry
