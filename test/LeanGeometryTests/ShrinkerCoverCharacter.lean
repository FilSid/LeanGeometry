module

import LeanGeometry.Geometry.Manifold.ShrinkerCoverCharacter
import Mathlib.Util.AssertNoSorry

open scoped ContDiff Manifold

example {N : Type*} [TopologicalSpace N] {D : N ≃ₜ N} {χ : ℂ}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H N] [FiniteDimensional ℝ E]
    [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    (hD : ContMDiff I I ∞ D) (hp : 0 < orderOf D)
    (hfree : ∀ j : ℕ, ¬ orderOf D ∣ j → ∀ y, (D ^ j) y ≠ y) (hχ : χ ^ orderOf D = 1) :
    ∃ k : ℕ, 0 < k ∧ ∃ h : Fin k → N → ℂ, (∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (h i)) ∧
      (∀ i x, h i (D x) = χ * h i x) ∧ ∀ x, ∑ i, ‖h i x‖ ^ 2 = 1 :=
  LeanGeometry.exists_normalized_smooth_cyclic_character hD hp hfree hχ

assert_no_sorry LeanGeometry.exists_normalized_smooth_cyclic_character
