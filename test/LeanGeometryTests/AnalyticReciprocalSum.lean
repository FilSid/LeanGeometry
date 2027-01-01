module

import LeanGeometry.Geometry.Complex.AnalyticReciprocalSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

example :
    ∃ K : ℂ × ℂ → ℂ, ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      AnalyticAt ℂ K (x + y, x * y) ∧ K (x + y, x * y) = x⁻¹ + y⁻¹ := by
  let Φ := fun p : ℂ × ℂ ↦ (p.1 + p.2, p.1 * p.2)
  let d := fun (g : Bool) (p : ℂ × ℂ) ↦ cond g p.1 p.2
  have hD : (∏ g, d g) ∈ holomorphicPullbackAlgebra Φ := by
    rw [Fintype.prod_bool]
    exact (mem_holomorphicPullbackAlgebra_iff Φ _).mpr ⟨Prod.snd, contDiff_snd, fun _ ↦ rfl⟩
  have hn : (fun p ↦ p.1 + p.2) ∈ holomorphicPullbackAlgebra Φ :=
    (mem_holomorphicPullbackAlgebra_iff Φ _).mpr ⟨Prod.fst, contDiff_fst, fun _ ↦ rfl⟩
  have he (p : ℂ × ℂ) (hp : ∀ g, d g p ≠ 0) :
      p.1 + p.2 = (∏ g, d g p) * ∑ g, (d g p)⁻¹ := by
    rw [Fintype.prod_bool, Fintype.sum_bool, mul_add, mul_inv_cancel_right₀ (hp false),
      mul_comm (d true p) (d false p), mul_inv_cancel_right₀ (hp true)]
    exact add_comm _ _
  obtain ⟨K, hK⟩ := exists_analyticAt_sum_inv_of_mem_holomorphicPullbackAlgebra Φ d hD
    ⟨_, hn, he⟩
  refine ⟨K, fun x y hx hy ↦ ?_⟩
  have h := hK (x, y) (by
    intro g
    cases g
    · exact hy
    · exact hx)
  rw [Fintype.sum_bool] at h
  exact h

assert_no_sorry exists_analyticAt_sum_inv_of_mem_holomorphicPullbackAlgebra

end LeanGeometry
