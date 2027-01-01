module

import LeanGeometry.Geometry.Complex.PolynomialZeroLocus
import LeanGeometry.Geometry.Complex.OrbitMoments
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MvPolynomial
open scoped ContDiff
example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) :
    let Z := Set.range (orbitMoments ρ)
    ∃ s : Finset (MvPolynomial (H ⊕ H → Option (Fin n)) ℂ),
      zeroLocus ℂ (vanishingIdeal ℂ Z) = {y | ∀ p ∈ s, aeval y p = 0} ∧
      (∀ p ∈ s, ContDiff ℂ ω (fun y : (H ⊕ H → Option (Fin n)) → ℂ ↦ aeval y p)) ∧
      ∀ x, ∀ p ∈ s, aeval (orbitMoments ρ x) p = 0 := by
  intro Z
  obtain ⟨s, he, hd⟩ := exists_finset_zeroLocus_contDiff (vanishingIdeal ℂ Z)
  refine ⟨s, he, hd, fun x ↦ ?_⟩
  have hx : orbitMoments ρ x ∈ zeroLocus ℂ (vanishingIdeal ℂ Z) :=
    zeroLocus_vanishingIdeal_le (k := ℂ) Z ⟨x, rfl⟩
  rw [he] at hx
  exact hx

assert_no_sorry contDiff_aeval_mvPolynomial
assert_no_sorry exists_finset_zeroLocus_contDiff

end LeanGeometry
