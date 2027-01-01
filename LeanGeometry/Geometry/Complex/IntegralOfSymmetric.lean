module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-! # Integrality over the elementary symmetric functions of a finite family -/

namespace LeanGeometry

open Polynomial

/-- If a subalgebra contains the elementary symmetric functions of a finite
family, then every member of the family is integral over the subalgebra. -/
public theorem isIntegral_of_aeval_esymm_mem {H A : Type*} [Fintype H] [CommRing A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) (f : H → A)
    (he : ∀ k ≤ Fintype.card H, MvPolynomial.aeval f (MvPolynomial.esymm H ℂ k) ∈ S) :
    ∀ i : H, IsIntegral S (f i) := by
  let p : A[X] := ∏ g : H, (X + C (f g))
  have hm : p.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
  have hd : p.natDegree ≤ Fintype.card H := calc
    _ ≤ ∑ g : H, (X + C (f g)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ : H, (1 : ℕ) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [natDegree_add_C]
      exact natDegree_X_le
    _ = Fintype.card H := by simp
  have hc (k : ℕ) : p.coeff k ∈ S := by
    by_cases hk : k ≤ Fintype.card H
    · have hk' : k ≤ (Finset.univ : Finset H).card := by simpa using hk
      rw [show p.coeff k = _ from Finset.prod_X_add_C_coeff Finset.univ f hk']
      simpa only [MvPolynomial.esymm, MvPolynomial.aeval_sum, MvPolynomial.aeval_prod,
        MvPolynomial.aeval_X, Finset.card_univ] using he (Fintype.card H - k) (Nat.sub_le _ _)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk))]
    exact S.zero_mem
  have hl : p ∈ lifts (algebraMap S A) :=
    p.lifts_iff_coeff_lifts.mpr fun k ↦ ⟨⟨_, hc k⟩, rfl⟩
  obtain ⟨q, hq, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hl hm
  intro i
  refine IsIntegral.of_neg ⟨q, hmon, ?_⟩
  rw [← eval_map, hq]
  simp only [p, eval_prod, eval_add, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (neg_add_cancel _)

end LeanGeometry
