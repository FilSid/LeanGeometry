module

import LeanGeometry.KahlerRicciFlow.AtlasMollifier
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter
open scoped ContDiff

assert_no_sorry KAWA.exists_forcing_mollifier

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {α : ℝ}

local notation "V" => (Fin n → ℂ)
local notation "J" => Icc (0 : ℝ) 1

example (hα : 0 < α) (hl : α ≤ 1) (r : ↥(chartForcing s e K α)) (i : ↥s) :
    ∃ u : ℕ → V × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j p, ‖u j p‖ ≤ ‖r‖) ∧
      (∀ j p q, ‖u j p - u j q‖ ≤ ‖r‖ * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ K i, ∀ t : ↥J,
        ‖u j (z,t.val) - r.val.1 ((e i).val.symm z,t)‖ ≤ ε :=
  exists_forcing_mollifier hα hl r i

-- A single stage works for the whole finite cover, with both original bounds.
example (hα : 0 < α) (hl : α ≤ 1) (r : ↥(chartForcing s e K α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ↥s → V × ℝ → ℝ, ∀ i, ContDiff ℝ ∞ (u i) ∧ (∀ p, ‖u i p‖ ≤ ‖r‖) ∧
      (∀ p q, ‖u i p - u i q‖ ≤ ‖r‖ * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      ∀ z ∈ K i, ∀ t : ↥J, ‖u i (z,t.val) - r.val.1 ((e i).val.symm z,t)‖ ≤ ε := by
  choose u hs hu hv ht using fun i : ↥s ↦ exists_forcing_mollifier hα hl r i
  obtain ⟨j, hj⟩ := (eventually_all.mpr fun i ↦ ht i ε hε).exists
  exact ⟨fun i ↦ u i j, fun i ↦ ⟨hs i j, hu i j, hv i j, hj i⟩⟩

end KAWA
