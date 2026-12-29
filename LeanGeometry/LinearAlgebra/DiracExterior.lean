module

public import Mathlib.Data.Finset.Sort
public import LeanGeometry.LinearAlgebra.DiracExteriorOperators
import Mathlib.Algebra.Module.BigOperators

/-!
# The exterior representation on all degrees

The column for a subset is obtained by wedging the corresponding columns in
increasing order, starting from the scalar unit. We show that creation and
contraction transform naturally. These identities determine the representation
and yield multiplicativity and compatibility with the Hermitian adjoint.
-/

@[expose] public section
noncomputable section

namespace LeanGeometry.Exterior

open Matrix

variable {n : ℕ}

/-- Left exterior multiplication by a column, linear in the matrix. -/
def columnCreate (i : Fin n) : M n →ₗ[ℂ] Spin n where
  toFun A := ∑ j, A j i • create j
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

theorem columnCreate_apply (i : Fin n) (A : M n) :
    columnCreate i A = ∑ j, A j i • create j := rfl

/-- Action of the matrix on all exterior powers, in their increasing-index bases. -/
def lift (A : M n) : Spin n :=
  Matrix.of fun I J ↦ ((J.sort (· ≤ ·)).map (fun i ↦ columnCreate i A)).prod I ∅

theorem lift_apply_empty (A : M n) (I : Finset (Fin n)) :
    lift A I ∅ = if I = ∅ then 1 else 0 := by
  simp only [lift, Matrix.of_apply, Finset.sort_empty, List.map_nil, List.prod_nil, Matrix.one_apply]

private theorem columnCreate_swap (A : M n) (i j : Fin n) :
    columnCreate i A * columnCreate j A = -(columnCreate j A * columnCreate i A) := by
  simp only [columnCreate_apply, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (create_create_add k l), smul_neg, smul_neg, smul_comm, neg_neg]

theorem columnCreate_sq (A : M n) (i : Fin n) : columnCreate i A * columnCreate i A = 0 := by
  have h := eq_neg_iff_add_eq_zero.mp (columnCreate_swap A i i)
  refine Matrix.ext fun I J ↦ ?_
  exact add_self_eq_zero.mp (congrArg (fun B : Spin n ↦ B I J) h)

private def word (A : M n) (J : Finset (Fin n)) : Spin n :=
  ((J.sort (· ≤ ·)).map (fun i ↦ columnCreate i A)).prod

private theorem word_insert (A : M n) {i : Fin n} {J : Finset (Fin n)}
    (h : ∀ j ∈ J, i < j) :
    word A (insert i J) = columnCreate i A * word A J := by
  have hi : i ∉ J := fun e ↦ (lt_irrefl i) (h i e)
  rw [word, Finset.sort_insert (· ≤ ·) (fun j hj ↦ (h j hj).le) hi, List.map_cons,
    List.prod_cons]
  rfl

private theorem columnCreate_mul_of_lt (A : M n) {i : Fin n} {J : Finset (Fin n)}
    (h : ∀ j ∈ J, i < j) :
    columnCreate i A * word A J =
      if i ∈ J then 0 else wedgeSign i J • word A (insert i J) := by
  have hi : i ∉ J := fun e ↦ (lt_irrefl i) (h i e)
  have he : J.filter (· < i) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj ↦ (h j hj).not_gt
  rw [ite_eq_right hi, word_insert A h, wedgeSign, he, Finset.card_empty, pow_zero, one_smul]

private theorem columnCreate_mul_word (A : M n) (i : Fin n) (J : Finset (Fin n)) :
    columnCreate i A * word A J =
      if i ∈ J then 0 else wedgeSign i J • word A (insert i J) := by
  induction J using Finset.induction_on_min with
  | empty => exact columnCreate_mul_of_lt A (fun j hj ↦ (Finset.notMem_empty j hj).elim)
  | insert j J hj ih =>
    rcases lt_trichotomy i j with h | rfl | h
    · apply columnCreate_mul_of_lt
      intro k hk
      exact (Finset.mem_insert.mp hk).elim (fun e ↦ e.symm ▸ h) (fun e ↦ h.trans (hj k e))
    · rw [word_insert A hj, ← Matrix.mul_assoc, columnCreate_sq, Matrix.zero_mul,
        ite_eq_left (Finset.mem_insert_self _ _)]
    · have hj' : j ∉ J := fun e ↦ (lt_irrefl j) (hj j e)
      have h' : ∀ k ∈ insert i J, j < k := by
        intro k hk
        exact (Finset.mem_insert.mp hk).elim (fun e ↦ e.symm ▸ h) (hj k)
      rw [word_insert A hj, ← Matrix.mul_assoc, columnCreate_swap, Matrix.neg_mul,
        Matrix.mul_assoc, ih, wedgeSign_insert i j hj', ite_eq_left h, Finset.insert_comm i j,
        word_insert A h']
      by_cases hi : i ∈ J
      · rw [ite_eq_left hi, ite_eq_left (Finset.mem_insert_of_mem hi), Matrix.mul_zero, neg_zero]
      · rw [ite_eq_right hi, ite_eq_right (show i ∉ insert j J from
          fun e ↦ (Finset.mem_insert.mp e).elim h.ne' hi), Matrix.mul_smul, neg_smul]

theorem lift_mul_create_eq (A : M n) (i : Fin n) :
    lift A * create i = columnCreate i A * lift A := by
  refine Matrix.ext fun I J ↦ ?_
  rw [mul_create_apply]
  change (if i ∈ J then 0 else word A (insert i J) I ∅ * wedgeSign i J) =
    (columnCreate i A * word A J) I ∅
  rw [columnCreate_mul_word]
  split
  · rfl
  · rw [Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem lift_mul_create (A : M n) (i : Fin n) :
    lift A * create i = ∑ j, A j i • (create j * lift A) := by
  rw [lift_mul_create_eq, columnCreate_apply, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.smul_mul _ _ _

/-- An intertwining operator vanishing on degree zero vanishes in every degree. -/
theorem eq_zero_of_mul_create (X : Spin n) (T : Fin n → Spin n)
    (h₀ : ∀ I, X I ∅ = 0) (h : ∀ i, X * create i = T i * X) : X = 0 := by
  refine Matrix.ext fun I J ↦ ?_
  rw [Matrix.zero_apply]
  induction J using Finset.induction_on generalizing I with
  | empty => exact h₀ I
  | insert i J hi ih =>
    apply mul_right_cancel₀ (wedgeSign_ne_zero i J)
    rw [← (mul_create_apply X i I J).trans (ite_eq_right hi), h, Matrix.mul_apply]
    simp only [ih, mul_zero, Finset.sum_const_zero, zero_mul]

/-- The image of the scalar unit and the action on creation operators determine the lift. -/
theorem lift_unique (A : M n) (X : Spin n)
    (h₀ : ∀ I, X I ∅ = if I = ∅ then 1 else 0)
    (h : ∀ i, X * create i = columnCreate i A * X) : lift A = X := by
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_create _ (fun i ↦ columnCreate i A) (fun I ↦ ?_) (fun i ↦ ?_)
  · rw [Matrix.sub_apply, lift_apply_empty, h₀, sub_self]
  · rw [Matrix.sub_mul, Matrix.mul_sub, lift_mul_create_eq, h]

@[simp] theorem lift_one (n : ℕ) : lift (1 : M n) = 1 := by
  refine lift_unique _ _ (fun I ↦ Matrix.one_apply) fun i ↦ ?_
  simp only [Matrix.one_mul, Matrix.mul_one, columnCreate_apply, Matrix.one_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem lift_mul_columnCreate (A B : M n) (i : Fin n) :
    lift A * columnCreate i B = columnCreate i (A * B) * lift A := by
  simp only [columnCreate_apply, Matrix.mul_sum, Matrix.mul_smul, lift_mul_create,
    Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [smul_smul, mul_comm]

theorem lift_mul (A B : M n) : lift (A * B) = lift A * lift B := by
  refine lift_unique _ _ (fun I ↦ ?_) (fun i ↦ ?_)
  · simp only [Matrix.mul_apply, lift_apply_empty, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · rw [Matrix.mul_assoc, lift_mul_create_eq, ← Matrix.mul_assoc, lift_mul_columnCreate,
      Matrix.mul_assoc]

theorem lift_apply_of_card_ne (A : M n) {I J : Finset (Fin n)} (h : I.card ≠ J.card) :
    lift A I J = 0 := by
  induction J using Finset.induction_on generalizing I with
  | empty =>
    exact (lift_apply_empty A I).trans (ite_eq_right (fun e ↦ h (congrArg Finset.card e)))
  | insert i J hi ih =>
    apply mul_right_cancel₀ (wedgeSign_ne_zero i J)
    rw [← (mul_create_apply (lift A) i I J).trans (ite_eq_right hi), lift_mul_create,
      Matrix.sum_apply, zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    suffices e : ∑ K, create j I K * lift A K J = 0 by rw [e, mul_zero]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    by_cases hK : K.card = J.card
    · rw [create_apply]
      by_cases hj : j ∈ K
      · rw [ite_eq_left hj, zero_mul]
      have hI : I ≠ insert j K := by
        intro e
        apply h
        rw [e, Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, hK]
      rw [ite_eq_right hj, ite_eq_right hI, zero_mul]
    · rw [ih hK, mul_zero]

private theorem annihilate_columnCreate_add (A : M n) (i k : Fin n) :
    annihilate i * columnCreate k A + columnCreate k A * annihilate i = A i k • (1 : Spin n) := by
  simp only [columnCreate_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Finset.sum_add_distrib, ← smul_add, annihilate_create_add,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem rowAnnihilate_create_add (A : M n) (i k : Fin n) :
    (∑ j, A i j • annihilate j) * create k + create k * (∑ j, A i j • annihilate j) =
      A i k • (1 : Spin n) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_add_distrib, ← smul_add, annihilate_create_add, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem annihilate_mul_lift_eq (A : M n) (i : Fin n) :
    annihilate i * lift A = lift A * (∑ j, A i j • annihilate j) := by
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_create _ (fun k ↦ -columnCreate k A) (fun I ↦ ?_) (fun k ↦ ?_)
  · simp only [Matrix.sub_apply, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply,
      Matrix.smul_apply, Finset.notMem_empty, ite_false, smul_zero,
      Finset.sum_const_zero, Matrix.mul_apply, lift_apply_empty, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, annihilate_apply, sub_self]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, lift_mul_create_eq, ← Matrix.mul_assoc,
      eq_sub_of_add_eq (annihilate_columnCreate_add A i k), Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_assoc (lift A), eq_sub_of_add_eq (rowAnnihilate_create_add A i k),
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc (lift A),
      lift_mul_create_eq, sub_sub_sub_cancel_left, Matrix.neg_mul, Matrix.mul_sub, neg_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]

theorem annihilate_mul_lift (A : M n) (i : Fin n) :
    annihilate i * lift A = ∑ j, A i j • (lift A * annihilate j) := by
  rw [annihilate_mul_lift_eq, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_smul _ _ _

theorem lift_conjTranspose (A : M n) : lift Aᴴ = (lift A)ᴴ := by
  refine lift_unique _ _ (fun I ↦ ?_) (fun i ↦ ?_)
  · rw [Matrix.conjTranspose_apply]
    by_cases hi : I = ∅
    · rw [hi, lift_apply_empty, ite_eq_left rfl, star_one]
    · have hc : (∅ : Finset (Fin n)).card ≠ I.card :=
        Ne.symm (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hi))
      rw [lift_apply_of_card_ne A hc, star_zero, ite_eq_right hi]
  · simpa only [annihilate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, columnCreate_apply,
      Matrix.conjTranspose_apply] using
      congrArg Matrix.conjTranspose (annihilate_mul_lift_eq A i)

end LeanGeometry.Exterior
end
end
