module

import LeanGeometry.Geometry.Kahler.ConeEquations
import Mathlib.Util.AssertNoSorry

/-! The homogeneous family has the same common zero set and a positive
sum of squared norms everywhere on the regular locus. -/

open MvPolynomial

example {Y : Type*} [TopologicalSpace Y] (Ψ : Flow ℝ Y)
    {d : ℕ} {q : Y → Fin d → ℂ} {β : Fin d → ℝ}
    (hscale : ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k)
    {R : Set Y} (hR : IsInvariant Ψ R)
    {ι : Type*} [Fintype ι] (h : ι → MvPolynomial (Fin d) ℂ)
    (heq : ∀ y, y ∈ R ↔ ∃ i, eval (q y) (h i) ≠ 0) :
    ∃ (N : ℕ) (H : Fin N → MvPolynomial (Fin d) ℂ) (α : Fin N → ℝ),
      (∀ y, y ∈ R ↔ 0 < ∑ i, ‖eval (q y) (H i)‖ ^ 2) ∧
      ∀ y t i, eval (q (Ψ t y)) (H i) = (Real.exp (α i * t) : ℂ) * eval (q y) (H i) := by
  obtain ⟨N, H, α, hH, hα⟩ := Ψ.exists_homogeneous_equations hscale hR h heq
  refine ⟨N, H, α, ?_, hα⟩
  intro y
  rw [hH]
  constructor
  · rintro ⟨i, hi⟩
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i,
      pow_pos (norm_pos_iff.mpr hi) 2⟩
  · intro hpos
    by_contra! hn
    simp [hn] at hpos

assert_no_sorry Flow.exists_homogeneous_equations
