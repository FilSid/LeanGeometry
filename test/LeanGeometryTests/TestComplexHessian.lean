module

import LeanGeometry.Bridges.Kahler.TestComplexHessian
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open KAWA TestFunction TopologicalSpace ContinuousAlternatingMap
open scoped Distributions

local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

-- In complex dimension m + 1 the complementary degree is m + m.
example {m : ℕ} {U : Opens (Fin (m + 1) → ℂ)} (φ : 𝓓(U, ℝ))
    (A : (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ) (z : Fin (m + 1) → ℂ)
    (v : Fin (2 + (m + m)) → (Fin (m + 1) → ℂ)) :
    testDDC U (m + m) (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ A) φ) z
      (v ∘ Fin.cast (Nat.add_comm (m + m) 2)) =
      pairedWedge μ (μ).continuous₂ (localDDC φ z) A v :=
  testDDC_smul_const φ A z (v ∘ Fin.cast (Nat.add_comm (m + m) 2))

assert_no_sorry testDDC
assert_no_sorry testDDC_smul_const

end LeanGeometry.Kahler
