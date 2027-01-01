module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Field

/-! # Normalization of a finite family of cutoffs -/

namespace LeanGeometry.Kahler

open scoped ContDiff

/-- Normalize the cutoffs by their sum. Every map along which the original
family pulls back to smooth functions has the same property for the new family. -/
public theorem exists_sum_eq_one_of_nonneg_cover {Q E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (φ : ι → Q → ℝ) (K : ι → Set Q)
    (hn : ∀ i b, 0 ≤ φ i b) (hc : ∀ b, ∃ i, φ i b = 1)
    (hK : ∀ i b, b ∉ K i → φ i b = 0) :
    ∃ ψ : ι → Q → ℝ, (∀ i b, 0 ≤ ψ i b) ∧ (∀ i b, b ∉ K i → ψ i b = 0) ∧
      (∀ b, ∑ i, ψ i b = 1) ∧
      ∀ (P : E → Q) (U : Set E), (∀ i, ContDiffOn ℝ ∞ (φ i ∘ P) U) →
        ∀ i, ContDiffOn ℝ ∞ (ψ i ∘ P) U := by
  let s (b : Q) := ∑ i, φ i b
  have hs (b : Q) : 0 < s b := by
    obtain ⟨i, hi⟩ := hc b
    exact Finset.sum_pos' (fun j _ ↦ hn j b) ⟨i, Finset.mem_univ _, by rw [hi]; exact zero_lt_one⟩
  refine ⟨fun i b ↦ φ i b / s b, fun i b ↦ div_nonneg (hn i b) (hs b).le,
    fun i b h ↦ by simp only [hK i b h, zero_div], ?_, ?_⟩
  · intro b
    rw [← Finset.sum_div]
    exact div_self (hs b).ne'
  · intro P U h i
    have hsum : ContDiffOn ℝ ∞ (s ∘ P) U :=
      ContDiffOn.sum (s := Finset.univ) (f := fun j ↦ φ j ∘ P) fun j _ ↦ h j
    exact (h i).div hsum fun x _ ↦ (hs (P x)).ne'

end LeanGeometry.Kahler
