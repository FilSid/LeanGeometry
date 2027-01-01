module

public import LeanGeometry.Geometry.Complex.OrbitMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Shifted coordinate products as linear functionals of orbit moments -/

public section
namespace LeanGeometry

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "I" => (H ⊕ H)
local notation "Y" => ((I → Option (Fin n)) → ℂ)

/-- Summing a product of shifted coordinates over the group gives a continuous
complex linear functional of the moments, independent of the point. -/
theorem exists_clm_orbitMoments_eq_sum_prod_sub (a : I → Option (Fin n)) (b : I → ℂ) :
    ∃ L : Y →L[ℂ] ℂ, ∀ z : E,
      L (orbitMoments ρ z) = ∑ g : H, ∏ i, ((a i).elim 1 (ρ g z) - b i) := by
  let d (s : Finset I) (i : I) := if i ∈ s then a i else none
  let c (s : Finset I) := ∏ i ∈ sᶜ, -b i
  let L : Y →L[ℂ] ℂ := ∑ s : Finset I, c s • ContinuousLinearMap.proj (d s)
  refine ⟨L, fun z ↦ ?_⟩
  have he (s : Finset I) :
      orbitMoments ρ z (d s) = ∑ g : H, ∏ i ∈ s, (a i).elim 1 (ρ g z) := by
    unfold orbitMoments
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Fintype.prod_ite_mem s (fun i ↦ (a i).elim 1 (ρ g z))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s <;> simp [d, hi]
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, he,
    sub_eq_add_neg, Fintype.prod_add]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, mul_comm]

end LeanGeometry
