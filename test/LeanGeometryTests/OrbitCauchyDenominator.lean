module

import LeanGeometry.Geometry.Complex.OrbitCauchyDenominator
import LeanGeometry.Geometry.Complex.ElementarySymmetricPowerSums
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

example :
    ∃ D : Y × E → ℂ, ContDiff ℂ ω D ∧
      ∀ z w : E, D (orbitMoments ρ z, w) = ∏ g : H, ∏ i, (w i - ρ g z i) := by
  let Φ := fun p : E × E ↦ (orbitMoments ρ p.1, p.2)
  let d := fun (g : H) (p : E × E) ↦ ∏ i, (p.2 i - ρ g p.1 i)
  have h := aeval_esymm_mem_of_sum_pow_mem (holomorphicPullbackAlgebra Φ) d
    (fun k _ ↦ sum_cauchyDenominator_pow_mem_holomorphicPullbackAlgebra ρ k) _ le_rfl
  have hu : Finset.powersetCard (Fintype.card H) (Finset.univ : Finset H) = {Finset.univ} :=
    Finset.powersetCard_self _
  simp only [MvPolynomial.esymm, hu, Finset.sum_singleton, map_prod, MvPolynomial.aeval_X] at h
  obtain ⟨D, hD, he⟩ := (mem_holomorphicPullbackAlgebra_iff Φ _).mp h
  exact ⟨D, hD, fun z w ↦ by simpa only [Φ, d, Finset.prod_apply] using he (z, w)⟩

assert_no_sorry exists_contDiff_orbitMoments_sum_prod_sub
assert_no_sorry sum_cauchyDenominator_pow_mem_holomorphicPullbackAlgebra

end LeanGeometry
