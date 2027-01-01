module

import LeanGeometry.Ilmanen1995.ExcisedWindowExhaustion
import Mathlib.Util.AssertNoSorry

/-! # Excised windows on the ambient space and on the proper limit domain -/

open LeanGeometry.Ilmanen1995 Filter Metric Set
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace X] [ChartedSpace Plane X] [NormedAddCommGroup E]
    {Q : Set E} {cap : E → ℝ} {H : ℕ → M → E} {f : X → E} {R : ℕ → ℝ}
    {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}

example (h : IsExcisedMaterialSequence Q cap H f R r K) :
    let W := fun n ↦ ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
    (∀ n, IsOpen (W n)) ∧ (∀ n m, n < m → closure (W n) ⊆ W m) ∧
      (∀ n, W n ⊆ Qᶜ) ∧ Monotone W ∧ (⋃ n, W n) = Qᶜ :=
  h.ambient_window_exhaustion

example [ProperSpace E] (h : IsExcisedMaterialSequence Q cap H f R r K)
    (hf : IsProperMap f) :
    let W := fun n ↦ ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
    let V := fun n ↦ f ⁻¹' W n
    (∀ n, IsOpen (W n)) ∧ (∀ n m, n < m → closure (W n) ⊆ W m) ∧
      (∀ n, W n ⊆ Qᶜ) ∧ Monotone W ∧ (⋃ n, W n) = Qᶜ ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, IsCompact (closure (V n))) ∧
      (∀ n m, n < m → closure (V n) ⊆ V m) ∧ Monotone V ∧ (⋃ n, V n) = f ⁻¹' Qᶜ ∧
      ∀ L : Set X, IsCompact L → L ⊆ f ⁻¹' Qᶜ → ∀ᶠ n in atTop, L ⊆ V n :=
  h.window_exhaustion hf

assert_no_sorry LeanGeometry.Ilmanen1995.IsExcisedMaterialSequence.ambient_window_exhaustion
assert_no_sorry LeanGeometry.Ilmanen1995.IsExcisedMaterialSequence.window_exhaustion
