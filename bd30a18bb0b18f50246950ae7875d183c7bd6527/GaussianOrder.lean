module

import LeanGeometry.MeanCurvatureFlow.Gaussian
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Huisken1990

-- Positivity of the kernel lets us compare signed weights.
theorem weightedGaussian_le_iff {E : Type*} [NormedAddCommGroup E] (n : ℕ)
    (x : E) {T t a b : ℝ} (ht : t < T) :
    a * backwardGaussian n T x t ≤ b * backwardGaussian n T x t ↔ a ≤ b :=
  mul_le_mul_iff_left₀ (backwardGaussian_pos n ht x)

assert_no_sorry weightedGaussian_le_iff
#print axioms weightedGaussian_le_iff
