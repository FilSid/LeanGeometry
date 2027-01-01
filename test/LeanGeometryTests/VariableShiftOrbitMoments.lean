module

import LeanGeometry.Geometry.Complex.VariableShiftOrbitMoments
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "I" => (H ⊕ H)
local notation "Y" => ((I → Option (Fin n)) → ℂ)

-- The full family of shifted products of a given length is a single
-- analytic function with values in a finite product.
example (k : ℕ) (hk : k ≤ Fintype.card H) :
    ∃ M : Y × E → (Fin k → Fin n) → ℂ, ContDiff ℂ ω M ∧
      ∀ z w : E, ∀ a : Fin k → Fin n,
        M (orbitMoments ρ z, w) a = ∑ g : H, ∏ i, (w (a i) - ρ g z (a i)) := by
  choose F hF he using exists_contDiff_orbitMoments_eq_sum_prod_sub ρ k hk
  exact ⟨fun p a ↦ F a p, contDiff_pi.mpr hF, fun z w a ↦ he a z w⟩

assert_no_sorry exists_contDiff_orbitMoments_eq_sum_prod_sub

end LeanGeometry
