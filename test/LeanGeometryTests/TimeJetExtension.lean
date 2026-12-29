module

import LeanGeometry.Analysis.PDE.TimeJetExtension
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E}

assert_no_sorry LeanGeometry.exists_time_jet_extension

example (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (a : ℕ → E → ℝ) (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U) :
    ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ n x, x ∈ K → iteratedDeriv n (fun t ↦ g (x, t)) 0 = a n x :=
  exists_time_jet_extension ho hk hku a ha

-- Read off the zero initial value and the prescribed initial velocity while
-- retaining the same extension for every higher order.
example (hk : IsCompact K) (a : ℕ → E → ℝ) (ha : ∀ n, ContDiff ℝ ∞ (a n))
    (hz : ∀ x ∈ K, a 0 x = 0) :
    ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, g (x, 0) = 0 ∧ deriv (fun t ↦ g (x, t)) 0 = a 1 x ∧
        ∀ n : ℕ, 2 ≤ n → iteratedDeriv n (fun t ↦ g (x, t)) 0 = a n x := by
  obtain ⟨g, hg, he⟩ := exists_time_jet_extension isOpen_univ hk (subset_univ K)
    a (fun n ↦ (ha n).contDiffOn)
  refine ⟨g, hg, fun x hx ↦ ⟨?_, ?_, fun n _ ↦ he n x hx⟩⟩
  · simpa using (he 0 x hx).trans (hz x hx)
  · simpa using he 1 x hx

end LeanGeometry
