module

import LeanGeometry.Analysis.PDE.ParabolicMollifier
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α C K : ℝ}

example (hα : 0 < α) (f : E × ℝ → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) :
    ∃ u : ℕ → E × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j p, ‖u j p‖ ≤ C) ∧
      (∀ j p q, ‖u j p - u j q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      TendstoUniformly u f atTop :=
  exists_smooth_parabolic_approximation hα f hC hK

-- The time traces at every spatial point retain the same temporal Hölder bound.
example (hα : 0 < α) (f : E × ℝ → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) :
    ∃ u : ℕ → E × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j x s t, ‖u j (x,s) - u j (x,t)‖ ≤ K * |s - t| ^ (α / 2)) ∧
      TendstoUniformly u f atTop := by
  obtain ⟨u, hs, _, hk, ht⟩ := exists_smooth_parabolic_approximation hα f hC hK
  refine ⟨u, hs, fun j x s t ↦ ?_, ht⟩
  simpa only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] using hk j (x,s) (x,t)

assert_no_sorry LeanGeometry.exists_smooth_parabolic_approximation
