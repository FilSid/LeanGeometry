module

import LeanGeometry.Bridges.Kahler.FiberVarianceAdjoint
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Distribution TopologicalSpace LineDeriv
open scoped Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
    {a : E → ℝ}

example (ha : ContDiff ℝ ∞ a) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ a x v) :=
  smooth_directional_coefficient ha v

example (ha : ContDiff ℝ ∞ a) (v : E) (T : 𝓓'(U, ℂ)) :
    ∂_{v} (smulLeftCLM ha T) =
      smulLeftCLM ha (∂_{v} T) + smulLeftCLM (smooth_directional_coefficient ha v) T :=
  lineDeriv_mul_distribution ha v T

example (ha : ContDiff ℝ ∞ a) (v : E) (T : 𝓓'(U, ℂ)) :
    ∂_{v} (∂_{v} (smulLeftCLM ha T)) =
      smulLeftCLM ha (∂_{v} (∂_{v} T)) +
        (2 : ℂ) • smulLeftCLM (smooth_directional_coefficient ha v) (∂_{v} T) +
        smulLeftCLM (smooth_directional_coefficient (smooth_directional_coefficient ha v) v) T :=
  second_lineDeriv_mul_distribution ha v T

assert_no_sorry LeanGeometry.Kahler.smooth_directional_coefficient
assert_no_sorry LeanGeometry.Kahler.lineDeriv_mul_distribution
assert_no_sorry LeanGeometry.Kahler.second_lineDeriv_mul_distribution
