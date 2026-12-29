module

import LeanGeometry.Analysis.PDE.ParabolicExtension
import LeanGeometry.Analysis.PDE.HolderGraph
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter
open scoped ContDiff

variable {E : Type*} {α C K : ℝ}

example [PseudoMetricSpace E] (hα : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K)
    (s : Set (E × ℝ)) (f : ↥s → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.val.1 q.val.1 ^ 2 +
      |p.val.2 - q.val.2|) ^ (α / 2)) :
    ∃ g : E × ℝ → ℝ, (∀ p : ↥s, g p.val = f p) ∧ (∀ p, ‖g p‖ ≤ C) ∧
      (∀ p q, ‖g p - g q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) :=
  exists_parabolic_extension hα hα₁ hC₀ hK₀ s f hC hK

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example (hα : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K)
    (s : Set (E × ℝ)) (f : ↥s → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.val.1 q.val.1 ^ 2 +
      |p.val.2 - q.val.2|) ^ (α / 2)) :
    ∃ u : ℕ → E × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j p, ‖u j p‖ ≤ C) ∧
      (∀ j p q, ‖u j p - u j q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      TendstoUniformly (fun j (p : ↥s) ↦ u j p.val) f atTop :=
  exists_smooth_parabolic_approximation_on hα hα₁ hC₀ hK₀ s f hC hK

-- Restriction to all pairs in a coordinate cylinder, including the diagonal.
example (hα : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K)
    (s : Set (E × ℝ)) (f : ↥s → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.val.1 q.val.1 ^ 2 +
      |p.val.2 - q.val.2|) ^ (α / 2)) :
    let d := fun z : ↥s × ↥s ↦ (dist z.1.val.1 z.2.val.1 ^ 2 +
      |z.1.val.2 - z.2.val.2|) ^ (α / 2)
    ∃ u : ℕ → E × ℝ → ℝ, ∃ v : ℕ → ↥(holderGraph Prod.fst Prod.snd d),
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j p, (v j).val.1 p = u j p.val) ∧
      (∀ j, ‖v j‖ ≤ max C K) ∧ TendstoUniformly (fun j p ↦ (v j).val.1 p) f atTop := by
  intro d
  obtain ⟨u, hs, hc, hk, ht⟩ :=
    exists_smooth_parabolic_approximation_on hα hα₁ hC₀ hK₀ s f hC hK
  have h₀ : 0 ≤ max C K := le_max_of_le_left hC₀
  have hv j (p : ↥s) : ‖u j p.val‖ ≤ max C K := le_max_of_le_left (hc j _)
  have hd (j : ℕ) (z : ↥s × ↥s) :
      ‖(u j z.1.val - u j z.2.val) / d z‖ ≤ max C K := by
    have h : 0 ≤ d z := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (abs_nonneg _)) _
    rcases h.eq_or_lt with hz | hp
    · rw [← hz, div_zero, norm_zero]
      exact h₀
    · rw [norm_div, Real.norm_of_nonneg h]
      exact le_max_of_le_right ((div_le_iff₀ hp).mpr (hk j _ _))
  choose v he using fun j ↦ holderGraph.exists_of_bound (a := Prod.fst) (b := Prod.snd)
    (d := d) (fun p ↦ u j p.val) (hv j) (hd j)
  refine ⟨u, v, hs, he, fun j ↦ ?_, ?_⟩
  · apply (holderGraph.norm_le_iff (v j) h₀).mpr
    simp only [he]
    exact ⟨hv j, hd j⟩
  · simpa only [he] using ht

assert_no_sorry LeanGeometry.exists_parabolic_extension
assert_no_sorry LeanGeometry.exists_smooth_parabolic_approximation_on
