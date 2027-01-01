module

public import LeanGeometry.Geometry.Complex.HolomorphicPullbackAlgebra
public import LeanGeometry.Geometry.Complex.VariableShiftOrbitMoments
import LeanGeometry.Geometry.Complex.MixedPowerSums
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-! # Power sums of the Cauchy denominators in orbit coordinates -/

public section
namespace LeanGeometry

open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- Products of shifted coordinates of arbitrary length have orbit sums
which are holomorphic in the moment coordinates and the shift together. -/
theorem exists_contDiff_orbitMoments_sum_prod_sub {I : Type*} [Fintype I] (a : I → Fin n) :
    ∃ F : Y × E → ℂ, ContDiff ℂ ω F ∧ ∀ z w : E,
      F (orbitMoments ρ z, w) = ∑ g : H, ∏ i, (w (a i) - ρ g z (a i)) := by
  let Φ := fun p : E × E ↦ (orbitMoments ρ p.1, p.2)
  let v := fun (g : H) (i : I) (p : E × E) ↦ p.2 (a i) - ρ g p.1 (a i)
  have h : (∑ g : H, ∏ i, v g i) ∈ holomorphicPullbackAlgebra Φ := by
    refine sum_prod_mem_of_bounded_mixed_sums _ v fun k hk b ↦ ?_
    obtain ⟨F, hd, he⟩ := exists_contDiff_orbitMoments_eq_sum_prod_sub ρ k hk (a ∘ b)
    refine (mem_holomorphicPullbackAlgebra_iff Φ _).mpr ⟨F, hd, fun p ↦ ?_⟩
    simp only [Φ, he, Function.comp_apply, Finset.sum_apply, Finset.prod_apply, v]
  obtain ⟨F, hd, he⟩ := (mem_holomorphicPullbackAlgebra_iff Φ _).mp h
  refine ⟨F, hd, fun z w ↦ ?_⟩
  simpa only [Φ, v, Finset.sum_apply, Finset.prod_apply] using he (z, w)

/-- Every power sum of the polydisc Cauchy denominators belongs to the
same pullback algebra. The assertion includes the constant power. -/
theorem sum_cauchyDenominator_pow_mem_holomorphicPullbackAlgebra (k : ℕ) :
    let Φ := fun p : E × E ↦ (orbitMoments ρ p.1, p.2)
    let d := fun (g : H) (p : E × E) ↦ ∏ i, (p.2 i - ρ g p.1 i)
    (∑ g : H, d g ^ k) ∈ holomorphicPullbackAlgebra Φ := by
  intro Φ d
  obtain ⟨F, hd, he⟩ := exists_contDiff_orbitMoments_sum_prod_sub ρ
    (Prod.snd : Fin k × Fin n → Fin n)
  refine (mem_holomorphicPullbackAlgebra_iff Φ _).mpr ⟨F, hd, fun p ↦ ?_⟩
  simp only [Φ, he, Finset.sum_apply, Pi.pow_apply, d, Fintype.prod_prod_type,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end LeanGeometry
