module

import LeanGeometry.Analysis.ExteriorCauchyIntegral
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MeasureTheory Metric Set

example {n : ℕ} {c z : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (ha : ∀ i, dist (z i) (c i) ≠ R i)
    (i j : Fin n) (hi : R i < dist (z i) (c i)) (k : ℕ) :
    (∯ w in T(c, R), (∏ l, (w l - z l))⁻¹ • (w j ^ k)) = 0 := by
  refine torusIntegral_prod_sub_inv_smul_eq_zero_of_notMem_pi_ball
    (f := fun w ↦ w j ^ k) hR (by fun_prop) ha ?_
  exact fun hz ↦ hi.not_ge (mem_ball.mp (hz i trivial)).le

assert_no_sorry torusIntegral_prod_sub_inv_smul_eq_zero_of_notMem_pi_ball

end LeanGeometry
