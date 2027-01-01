module

import LeanGeometry.Analysis.TestFunctionExtension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open TopologicalSpace
open scoped ContDiff Distributions

-- A complex-valued real alternating form on a uniformizing chart.
example {n k : ℕ} {U : Opens (Fin n → ℂ)} {K : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hzero : ∀ z ∈ U, z ∉ K → f z = 0) :
    ∃ θ : 𝓓(U, (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
      (∀ z ∈ U, θ z = f z) ∧ tsupport θ ⊆ K :=
  exists_testFunction_of_contDiffOn hK hKU hf hzero

assert_no_sorry exists_testFunction_of_contDiffOn

end LeanGeometry
