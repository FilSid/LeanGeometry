module
public import LeanGeometry.MeanCurvatureFlow.Brakke.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open LeanGeometry.MeanCurvatureFlow.Brakke Set
open scoped ContDiff Topology

namespace TimeReview

/-- A C¹ test with compact support at each time can escape every common compact.
The scalar construction g(tx) has value one at x = 1/t, yet vanishes at time zero. -/
theorem escaping_support :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ p, 0 ≤ φ p) ∧
      (∀ t : ℝ, ∃ K : Set ℝ, IsCompact K ∧ ∀ x ∉ K, φ (x,t) = 0) ∧
      ¬ IsTestOn univ 0 1 φ := by
  obtain ⟨g, sub, cpt, diff, unit, gx⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one))
  have ho : g 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun mem ↦ (lt_irrefl (0 : ℝ)) (sub mem))
  let φ : ℝ × ℝ → ℝ := fun p ↦ g (p.2 * p.1)
  refine ⟨φ, diff.comp (contDiff_snd.mul contDiff_fst), fun p ↦ (unit (mem_range_self _)).1, ?_, ?_⟩
  · intro t
    refine ⟨(fun y ↦ t⁻¹ * y) '' tsupport g, cpt.isCompact.image
      (continuous_const.mul continuous_id), ?_⟩
    intro x hx
    by_cases ht : t = 0
    · simp [φ, ht, ho]
    · change g (t * x) = 0
      exact image_eq_zero_of_notMem_tsupport fun mem ↦ hx ⟨t*x, mem, inv_mul_cancel_left₀ ht x⟩
  · intro h
    obtain ⟨K, hK, _, supp⟩ := h.2
    obtain ⟨R, bound⟩ := hK.isBounded.exists_norm_le
    let y := max R 0 + 1
    have big : R < y := (le_max_left R 0).trans_lt (lt_add_one _)
    have one : 1 ≤ y := le_add_of_nonneg_left (le_max_right _ _)
    have pos : 0 < y := zero_lt_one.trans_le one
    have hy : y ∉ K := fun mem ↦ big.not_ge ((le_abs_self y).trans (bound y mem))
    have ht : y⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr pos).le, inv_le_one_of_one_le₀ one⟩
    have vanish := supp y⁻¹ ht y (mem_univ _) hy
    simp [φ, pos.ne', gx] at vanish

#print axioms escaping_support
end TimeReview
