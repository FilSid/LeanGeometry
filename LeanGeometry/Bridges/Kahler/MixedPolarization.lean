module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-! # Polarization from positive diagonal tests

A symmetric multilinear functional vanishing on the diagonal of an
additive cone vanishes on mixed tuples from that cone. One fixed
positive background then handles any tuple whose entries lie in the
cone after adding this background. This allows degenerate factors in
the integration by parts formula without putting a degenerate metric
in the divergence theorem.
-/

public section
namespace LeanGeometry.Kahler

open Equiv Function

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Polarization on an additive cone and its translate, including
the constant functional in arity zero. -/
theorem eq_zero_of_diagonal_translate (P : M → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (F : (Fin n → M) →ₘₗ[ℝ] ℝ) (hs : ∀ A (σ : Perm (Fin n)), F (A ∘ σ) = F A)
    (hdiag : ∀ a, P a → F (fun _ ↦ a) = 0)
    {G : M} (hG : P G) (A : Fin n → M) (hA : ∀ i, P (G + A i)) : F A = 0 := by
  have hall (B : Fin n → M) (hB : ∀ i, P (B i)) : F B = 0 := by
    by_cases hn : Nonempty (Fin n)
    · have ht : ∀ S : Finset (Fin n), F (fun _ ↦ ∑ i ∈ S, B i) = 0 := by
        intro S
        rcases S.eq_empty_or_nonempty with h | h
        · rw [h, Finset.sum_empty]
          exact F.map_zero
        exact hdiag _ (Finset.sum_induction_nonempty B P hadd h (fun i _ ↦ hB i))
      have h := F.sum_neg_one_pow_card_smul_apply_sum_compl B
      have hσ (σ : Perm (Fin n)) : F (fun i ↦ B (σ i)) = F B := hs B σ
      simp only [ht, smul_zero, Finset.sum_const_zero, hσ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast n.factorial_ne_zero)
    · have he : B = (fun _ ↦ G) := funext fun i ↦ (hn ⟨i⟩).elim
      rw [he, hdiag _ hG]
  suffices ∀ S : Finset (Fin n), ∀ B : Fin n → M, (∀ i ∈ S, B i = A i) →
      (∀ i ∉ S, P (B i)) → F B = 0 from
    this Finset.univ A (fun _ _ ↦ rfl) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun B _ hB ↦ hall B (by simpa using hB)
  | @insert i S hi ih =>
    intro B hB hp
    have hzero (c : M) (hc : P c) : F (update B i c) = 0 := by
      refine ih _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · rw [update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
        exact hB j (Finset.mem_insert_of_mem hj)
      · by_cases h : j = i
        · subst j
          rwa [update_self]
        rw [update_of_ne h]
        exact hp j (by simp [h, hj])
    have h := hzero (G + B i) (by rw [hB i (Finset.mem_insert_self _ _)]; exact hA i)
    rwa [F.map_update_add, update_eq_self, hzero _ hG, zero_add] at h

end LeanGeometry.Kahler
