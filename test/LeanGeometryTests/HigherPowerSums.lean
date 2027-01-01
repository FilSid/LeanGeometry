module

import LeanGeometry.Geometry.Complex.HigherPowerSums
import LeanGeometry.Geometry.Complex.OrbitMomentPolynomial
import LeanGeometry.LinearAlgebra.CoordinatePowerSums
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MvPolynomial

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (j : Fin n) (k : ℕ) :
    ∃ p : MvPolynomial (H ⊕ H → Option (Fin n)) ℂ,
      ∀ z, aeval (orbitMoments ρ z) p = ∑ g : H, (ρ g z j) ^ k := by
  let φ := aeval (R := ℂ) (orbitMomentPolynomial ρ)
  let f := fun g : H ↦ orbitLinearCoord ρ g j
  have hp (l : ℕ) (hl : l ≤ Fintype.card H) : (∑ g, f g ^ l) ∈ φ.range := by
    obtain ⟨a, ha⟩ := exists_sum_prod_option_eq_sum_pow (orbitLinearCoord ρ) j l hl
    refine ⟨X a, ?_⟩
    change φ (X a) = _
    rw [show φ (X a) = orbitMomentPolynomial ρ a from aeval_X _ _]
    exact ha
  obtain ⟨p, he⟩ := sum_pow_mem_of_sum_pow_mem_le_card φ.range f hp k
  refine ⟨p, fun z ↦ ?_⟩
  change aeval (R := ℂ) (orbitMomentPolynomial ρ) p = ∑ g, f g ^ k at he
  have ha := comp_aeval_apply (orbitMomentPolynomial ρ) (aeval (R := ℂ) z) p
  rw [he] at ha
  simpa only [f, map_sum, map_pow, aeval_orbitLinearCoord, aeval_orbitMomentPolynomial] using ha.symm

assert_no_sorry sum_pow_mem_of_sum_pow_mem_le_card

end LeanGeometry
