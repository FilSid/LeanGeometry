module

import LeanGeometry.Geometry.Complex.OrbitMomentZeroLocus
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MvPolynomial

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) :
    ∃ s : Finset (MvPolynomial (H ⊕ H → Option (Fin n)) ℂ),
      ∀ y : (H ⊕ H → Option (Fin n)) → ℂ, (∀ p ∈ s, aeval y p = 0) ↔
        ∃ z : Fin n → ℂ, ∀ x, orbitMoments ρ x = y ↔ ∃ g : H, ρ g x = z := by
  obtain ⟨s, hs, -⟩ := exists_range_orbitMoments_eq_zeroLocus ρ
  refine ⟨s, fun y ↦ ?_⟩
  change y ∈ {a | ∀ p ∈ s, aeval a p = 0} ↔ _
  rw [← hs]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, fun x ↦ orbitMoments_eq_iff ρ x z⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, (hz z).mpr ⟨1, by rw [map_one]; rfl⟩⟩

assert_no_sorry isIntegral_orbitMomentPolynomial
assert_no_sorry exists_range_orbitMoments_eq_zeroLocus

end LeanGeometry
