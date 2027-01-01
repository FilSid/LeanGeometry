module

public import LeanGeometry.Geometry.Complex.HolomorphicPullbackAlgebra
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.BigOperators.Pi

/-! # Analytic lifts of sums of reciprocals -/

public section
namespace LeanGeometry

/-- Entire lifts of a common denominator and numerator give a single
analytic representative for the sum of reciprocals wherever all factors are nonzero. -/
theorem exists_analyticAt_sum_inv_of_mem_holomorphicPullbackAlgebra
    {X Y H : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype H]
    (Φ : X → Y) (d : H → X → ℂ)
    (hD : (∏ g, d g) ∈ holomorphicPullbackAlgebra Φ)
    (hN : ∃ N : X → ℂ, N ∈ holomorphicPullbackAlgebra Φ ∧
      ∀ x, (∀ g, d g x ≠ 0) → N x = (∏ g, d g x) * ∑ g, (d g x)⁻¹) :
    ∃ K : Y → ℂ, ∀ x, (∀ g, d g x ≠ 0) →
      AnalyticAt ℂ K (Φ x) ∧ K (Φ x) = ∑ g, (d g x)⁻¹ := by
  obtain ⟨N, hn, he⟩ := hN
  obtain ⟨A, hA, ha⟩ := (mem_holomorphicPullbackAlgebra_iff Φ N).mp hn
  obtain ⟨B, hB, hb⟩ := (mem_holomorphicPullbackAlgebra_iff Φ _).mp hD
  refine ⟨A / B, fun x hx ↦ ?_⟩
  have hbx : B (Φ x) = ∏ g, d g x := by rw [hb, Finset.prod_apply]
  have hp : (∏ g, d g x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hx g
  have hne : B (Φ x) ≠ 0 := hbx ▸ hp
  refine ⟨hA.contDiffAt.analyticAt.div hB.contDiffAt.analyticAt hne, ?_⟩
  rw [Pi.div_apply, ha, hbx, he x hx, mul_div_cancel_left₀ _ hp]

end LeanGeometry
