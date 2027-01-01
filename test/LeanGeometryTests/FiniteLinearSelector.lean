module

import LeanGeometry.Bridges.Kahler.FiniteLinearSelector
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory Set

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
local notation "V" => (Fin m → ℂ)

variable (τ : ContRepresentation ℂ H (Fin m → ℂ))
    {S : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ} {r : ℕ}

assert_no_sorry card_smul_integral_eq_card_smul_setIntegral
assert_no_sorry inv_card_smul_integral_eq_one_sub_inv_smul_setIntegral

example (K : Subgroup H) (hS : MeasurableSet S) (hf : Integrable f)
    (h : ∀ g p, f p = |((τ g).restrictScalars ℝ).det| • f (τ g p))
    (hc : ∀ᵐ p, f p ≠ 0 → Nonempty ({g : H // τ g p ∈ S} ≃ K)) :
    (Nat.card H : ℝ)⁻¹ • (((Nat.card K : ℝ) - 1) • (∫ p, f p)) =
      (1 - 1 / (Nat.card K : ℝ)) • ∫ p in S, f p := by
  refine inv_card_smul_integral_eq_one_sub_inv_smul_setIntegral τ hS hf h Nat.card_pos ?_
  filter_upwards [hc] with p hp hne
  exact Nat.card_congr (hp hne).some

end LeanGeometry.Kahler
