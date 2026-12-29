module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Exterior creation and contraction in coordinates

Rows and columns are indexed by finite subsets in increasing order, including the
empty set for degree zero. Left exterior multiplication inserts a new index with
the sign of the reordering. Its conjugate transpose is the corresponding contraction.
We prove the canonical anticommutation relations and identify the number operator.
-/

@[expose] public section
noncomputable section

namespace LeanGeometry.Exterior

open Matrix

/-- Matrices in the original coordinates. -/
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Matrices acting on all degrees of the complex exterior algebra. -/
abbrev Spin (n : ℕ) := Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ

variable {n : ℕ}

/-- Sign of moving the new first factor past the smaller indices. -/
def wedgeSign (i : Fin n) (J : Finset (Fin n)) : ℂ := (-1) ^ (J.filter (· < i)).card

theorem wedgeSign_mul_self (i : Fin n) (J : Finset (Fin n)) :
    wedgeSign i J * wedgeSign i J = 1 := by
  rw [wedgeSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem wedgeSign_ne_zero (i : Fin n) (J : Finset (Fin n)) : wedgeSign i J ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem wedgeSign_insert (i j : Fin n) {J : Finset (Fin n)} (hj : j ∉ J) :
    wedgeSign i (insert j J) = if j < i then -wedgeSign i J else wedgeSign i J := by
  unfold wedgeSign
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h ↦ hj (Finset.mem_filter.mp h).1),
      pow_succ, mul_neg_one]
  · rfl

private theorem wedgeSign_erase (i : Fin n) (J : Finset (Fin n)) :
    wedgeSign i (J.erase i) = wedgeSign i J := by
  by_cases h : i ∈ J
  · have e := wedgeSign_insert i i (Finset.notMem_erase i J)
    simpa only [Finset.insert_erase h, lt_irrefl, ite_false] using e.symm
  · rw [Finset.erase_eq_of_notMem h]

private theorem wedgeSign_swap {i j : Fin n} {J : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ J) (hj : j ∉ J) :
    wedgeSign i (insert j J) * wedgeSign j J =
      -(wedgeSign j (insert i J) * wedgeSign i J) := by
  rw [wedgeSign_insert i j hj, wedgeSign_insert j i hi]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, neg_mul, neg_neg, mul_comm]
  · rw [ite_eq_left h, ite_eq_right h.not_gt, neg_mul, mul_comm]

/-- Exterior multiplication by the coordinate vector on the left. -/
def create (i : Fin n) : Spin n :=
  Matrix.of fun I J ↦ if i ∈ J then 0 else if I = insert i J then wedgeSign i J else 0

/-- Contraction by the corresponding coordinate covector. -/
def annihilate (i : Fin n) : Spin n := (create i)ᴴ

theorem create_apply (i : Fin n) (I J : Finset (Fin n)) :
    create i I J = if i ∈ J then 0 else if I = insert i J then wedgeSign i J else 0 := rfl

theorem annihilate_apply (i : Fin n) (I J : Finset (Fin n)) :
    annihilate i I J = if i ∈ J then if I = J.erase i then wedgeSign i J else 0 else 0 := by
  rw [annihilate, Matrix.conjTranspose_apply, create_apply]
  by_cases hi : i ∈ I
  · have h : I ≠ J.erase i := fun h ↦ Finset.notMem_erase i J (h ▸ hi)
    simp only [ite_eq_left hi, ite_eq_right h, star_zero, ite_self]
  rw [ite_eq_right hi]
  by_cases hj : i ∈ J
  · have h : J = insert i I ↔ I = J.erase i :=
      ⟨fun h ↦ by rw [h, Finset.erase_insert hi], fun h ↦ by rw [h, Finset.insert_erase hj]⟩
    rw [ite_eq_left hj, if_congr h rfl rfl]
    split
    · next e =>
      rw [e, wedgeSign_erase, wedgeSign, star_pow, star_neg, star_one]
    · exact star_zero _
  · rw [ite_eq_right hj, ite_eq_right (show J ≠ insert i I from
      fun h ↦ hj (h.symm ▸ Finset.mem_insert_self i I)), star_zero]

theorem mul_create_apply (B : Spin n) (i : Fin n) (I J : Finset (Fin n)) :
    (B * create i) I J = if i ∈ J then 0 else B I (insert i J) * wedgeSign i J := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ J
  · simp only [create_apply, ite_eq_left hi, mul_zero, Finset.sum_const_zero]
  · simp only [create_apply, ite_eq_right hi, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

theorem mul_annihilate_apply (B : Spin n) (i : Fin n) (I J : Finset (Fin n)) :
    (B * annihilate i) I J = if i ∈ J then B I (J.erase i) * wedgeSign i J else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ J
  · simp only [annihilate_apply, ite_eq_left hi, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · simp only [annihilate_apply, ite_eq_right hi, mul_zero, Finset.sum_const_zero]

private theorem notMem_insert_of_ne {i j : Fin n} {J : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ J) : i ∉ insert j J :=
  fun h ↦ (Finset.mem_insert.mp h).elim hij hi

theorem create_create_add (i j : Fin n) : create i * create j + create j * create i = 0 := by
  refine Matrix.ext fun I J ↦ ?_
  rw [Matrix.add_apply, mul_create_apply, mul_create_apply, Matrix.zero_apply, create_apply,
    create_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finset.mem_insert_self, ite_true, zero_mul, ite_self, add_zero]
  by_cases hi : i ∈ J
  · simp only [ite_eq_left hi, Finset.mem_insert_of_mem hi, ite_true, zero_mul, ite_self, zero_add]
  by_cases hj : j ∈ J
  · simp only [ite_eq_left hj, Finset.mem_insert_of_mem hj, ite_true, zero_mul, ite_self, zero_add]
  rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right (notMem_insert_of_ne hij hi),
    ite_eq_right (notMem_insert_of_ne hij.symm hj), Finset.insert_comm i j]
  split
  · rw [wedgeSign_swap hij hi hj, neg_add_cancel]
  · rw [zero_mul, zero_mul, zero_add]

theorem annihilate_annihilate_add (i j : Fin n) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  simpa only [annihilate, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose (create_create_add j i)

theorem create_mul_annihilate_apply (i : Fin n) (I J : Finset (Fin n)) :
    (create i * annihilate i) I J = if i ∈ J then if I = J then 1 else 0 else 0 := by
  rw [mul_annihilate_apply, create_apply, ite_eq_right (Finset.notMem_erase i J), wedgeSign_erase]
  split
  · next hi =>
    rw [Finset.insert_erase hi, ite_mul, wedgeSign_mul_self, zero_mul]
  · rfl

theorem annihilate_create_add (i j : Fin n) :
    annihilate i * create j + create j * annihilate i = if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    refine Matrix.ext fun I J ↦ ?_
    rw [Matrix.add_apply, mul_create_apply, annihilate_apply, create_mul_annihilate_apply,
      ite_eq_left (Finset.mem_insert_self i J), Matrix.one_apply]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, ite_eq_left hi, zero_add]
    · rw [ite_eq_right hi, ite_eq_right hi, add_zero, Finset.erase_insert hi, wedgeSign_insert i i hi,
        ite_eq_right (lt_irrefl _), ite_mul, wedgeSign_mul_self, zero_mul]
  rw [ite_eq_right hij]
  refine Matrix.ext fun I J ↦ ?_
  rw [Matrix.add_apply, mul_create_apply, mul_annihilate_apply, Matrix.zero_apply, create_apply,
    annihilate_apply]
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        zero_mul, zero_add]
    rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left (Finset.mem_insert_of_mem hi),
      ite_eq_right (show j ∉ J.erase i from fun h ↦ hj (Finset.mem_erase.mp h).2),
      Finset.erase_insert_of_ne hij.symm]
    split
    · have e := wedgeSign_insert j i (Finset.notMem_erase i J)
      rw [Finset.insert_erase hi] at e
      rw [wedgeSign_insert i j hj, e]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [ite_eq_left h, ite_eq_right h.not_gt, mul_neg, mul_comm, neg_add_cancel]
      · rw [ite_eq_left h, ite_eq_right h.not_gt, neg_mul, mul_comm, neg_add_cancel]
    · rw [zero_mul, zero_mul, zero_add]
  · rw [ite_eq_right hi, ite_eq_right (notMem_insert_of_ne hij hi), zero_mul, ite_self, zero_add]

theorem sum_create_mul_annihilate (n : ℕ) :
    ∑ i : Fin n, create i * annihilate i =
      Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) := by
  refine Matrix.ext fun I J ↦ ?_
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [create_mul_annihilate_apply]
  split
  · next e =>
    subst J
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · simp only [ite_self, Finset.sum_const_zero]

/-- Infinitesimal action on exterior powers, replacing one factor at a time. -/
def infinitesimal : M n →ₗ[ℂ] Spin n where
  toFun A := ∑ i, ∑ j, A i j • (create i * annihilate j)
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

theorem infinitesimal_apply (A : M n) :
    infinitesimal A = ∑ i, ∑ j, A i j • (create i * annihilate j) := rfl

end LeanGeometry.Exterior
end
end
