module

public import LeanGeometry.Geometry.Complex.OrbitCauchyDenominator
import LeanGeometry.Geometry.Complex.ElementarySymmetricPowerSums
import LeanGeometry.Geometry.Complex.ElementarySymmetricReciprocal
import LeanGeometry.Geometry.Complex.AnalyticReciprocalSum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-! # The sum of Cauchy kernels on a finite orbit -/

public section
namespace LeanGeometry

open Filter Topology Metric Set
open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- A single kernel in the ambient variables represents the sum of
Cauchy kernels at all translates whenever no denominator vanishes. -/
theorem exists_analyticAt_orbitCauchyKernel :
    ∃ K : Y × E → ℂ, ∀ z w : E, (∀ g : H, ∀ i, w i ≠ ρ g z i) →
      AnalyticAt ℂ K (orbitMoments ρ z, w) ∧
        K (orbitMoments ρ z, w) = ∑ g : H, (∏ i, (w i - ρ g z i))⁻¹ := by
  let Φ := fun p : E × E ↦ (orbitMoments ρ p.1, p.2)
  let d := fun (g : H) (p : E × E) ↦ ∏ i, (p.2 i - ρ g p.1 i)
  have h := aeval_esymm_mem_of_sum_pow_mem (holomorphicPullbackAlgebra Φ) d
    (fun k _ ↦ sum_cauchyDenominator_pow_mem_holomorphicPullbackAlgebra ρ k)
  have hD : (∏ g, d g) ∈ holomorphicPullbackAlgebra Φ := by
    have hu : Finset.powersetCard (Fintype.card H) (Finset.univ : Finset H) = {Finset.univ} :=
      Finset.powersetCard_self _
    simpa only [MvPolynomial.esymm, hu, Finset.sum_singleton, map_prod, MvPolynomial.aeval_X]
      using h _ le_rfl
  have hN := h (Fintype.card H - 1) (Nat.sub_le _ _)
  obtain ⟨K, hK⟩ := exists_analyticAt_sum_inv_of_mem_holomorphicPullbackAlgebra Φ d hD
    ⟨_, hN, fun x hx ↦ by
      have he := aeval_esymm_card_sub_one (fun g ↦ d g x) hx
      simpa only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
        Finset.sum_apply, Finset.prod_apply] using he⟩
  refine ⟨K, fun z w hw ↦ hK (z, w) fun g ↦ ?_⟩
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hw g i)

end LeanGeometry
