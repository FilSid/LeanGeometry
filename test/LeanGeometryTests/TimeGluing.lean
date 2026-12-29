module

import LeanGeometry.Analysis.PDE.TimeGluing
import Mathlib.Util.AssertNoSorry

open Set LeanGeometry

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "J" => (Icc (0 : ℝ) 1)
local notation "t₀" => (⟨0, by simp⟩ : ↥J)
local notation "t₁" => (⟨1, by simp⟩ : ↥J)

assert_no_sorry LeanGeometry.surjective_of_time_slices

variable (τ : P → ℝ) (hτ : ∀ p, τ p ∈ J)
    (f : P → F →ₗ[ℝ] ℝ) (hf : ∀ y : F, (∀ p, f p y = 0) → y = 0)
    (T : ↥J × ↥J → E →L[ℝ] F) (hT : Continuous T)
    (hd : ∀ a, Function.Bijective (T (a,a)))
    (he : ∀ a b : ↥J, ∀ u p, a.val ≤ τ p → τ p ≤ b.val →
      f p (T (a,b) u) = f p (T (t₀,t₁) u))
    (hc : ∀ a b : ↥J, ∀ u, (∀ p, τ p ≤ a.val → f p (T (a,b) u) = 0) →
      ∀ p, τ p ≤ a.val → f p (T (t₀,t₁) u) = 0)

include hτ hf hT hd he hc

example : Function.Surjective (T (t₀,t₁)) :=
  surjective_of_time_slices τ hτ f hf T hT hd he hc

-- Combine the gluing result with injectivity from a global maximum
-- principle. One inverse bound then controls differences of solutions.
example (hi : Function.Injective (T (t₀,t₁))) :
    ∃ C : ℝ, ∀ u v : E, ‖u - v‖ ≤ C * ‖T (t₀,t₁) u - T (t₀,t₁) v‖ := by
  have hs := surjective_of_time_slices τ hτ f hf T hT hd he hc
  let L := ContinuousLinearEquiv.ofBijective (T (t₀,t₁))
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨‖(L.symm : F →L[ℝ] E)‖, fun u v ↦ ?_⟩
  have h := (L.symm : F →L[ℝ] E).le_opNorm (L (u-v))
  change ‖L.symm (L (u-v))‖ ≤ _ at h
  rw [L.symm_apply_apply] at h
  rw [← map_sub]
  exact h
