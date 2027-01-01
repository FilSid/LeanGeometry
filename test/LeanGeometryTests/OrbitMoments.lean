module

import LeanGeometry.Geometry.Complex.OrbitMoments
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped ContDiff

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (x : Fin n → ℂ) :
    ContDiff ℝ ∞ (orbitMoments ρ) ∧ IsClosed (Set.range (orbitMoments ρ)) ∧
    orbitMoments ρ ⁻¹' {orbitMoments ρ x} = Set.range (fun g : H ↦ ρ g x) := by
  refine ⟨((contDiff_orbitMoments ρ).restrict_scalars ℝ).of_le (by simp), ?_, ?_⟩
  · simpa only [Set.image_univ] using (isProperMap_orbitMoments ρ).isClosedMap _ isClosed_univ
  · ext y
    exact eq_comm.trans (orbitMoments_eq_iff ρ x y)

assert_no_sorry orbitMoments
assert_no_sorry orbitMoments_eq_iff
assert_no_sorry contDiff_orbitMoments
assert_no_sorry isProperMap_orbitMoments

end LeanGeometry
