module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # The next-to-last elementary symmetric function -/

public section
namespace LeanGeometry

/-- For a nonempty family of nonzero complex numbers, the elementary symmetric
function of degree one less than the cardinality is the product of all the
entries times the sum of their reciprocals. -/
theorem aeval_esymm_card_sub_one {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (v : H → ℂ) (hv : ∀ g, v g ≠ 0) :
    MvPolynomial.aeval v (MvPolynomial.esymm H ℂ (Fintype.card H - 1)) =
      (∏ g, v g) * ∑ g, (v g)⁻¹ := by
  simp only [MvPolynomial.esymm, MvPolynomial.aeval_sum, MvPolynomial.aeval_prod,
    MvPolynomial.aeval_X, Finset.mul_sum]
  symm
  refine Finset.sum_nbij Finset.univ.erase ?_ Finset.univ.erase_injOn ?_ ?_
  · intro g hg
    rw [Finset.mem_powersetCard_univ, Finset.card_erase_of_mem hg, Finset.card_univ]
  · intro s hs
    have hc : sᶜ.card = 1 := by
      rw [Finset.card_compl, Finset.mem_powersetCard_univ.mp hs,
        Nat.sub_sub_self (show 1 ≤ Fintype.card H from Fintype.card_pos)]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
    exact ⟨g, Finset.mem_univ _, by rw [← Finset.compl_singleton, ← hg, compl_compl]⟩
  · intro g hg
    rw [← Finset.prod_erase_mul Finset.univ v hg, mul_inv_cancel_right₀ (hv g)]

end LeanGeometry
