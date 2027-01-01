module

public import Mathlib.Analysis.Distribution.TestFunction

/-! # Extension by zero to a test function

A smooth function on an open set that vanishes off a compact subset
extends by zero with topological support in that same compact set.
-/

namespace LeanGeometry

open TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend by zero without changing any values on the open set.
The original function is unrestricted outside the open set. -/
public theorem exists_testFunction_of_contDiffOn {U : Opens E} {K : Set E} {f : E → F}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hzero : ∀ z ∈ U, z ∉ K → f z = 0) :
    ∃ θ : 𝓓(U, F), (∀ z ∈ U, θ z = f z) ∧ tsupport θ ⊆ K := by
  let g := K.indicator f
  have hs : tsupport g ⊆ K := closure_minimal Set.support_indicator_subset hK.isClosed
  have he (z : E) (hz : z ∈ U) : g z = f z := by
    by_cases hk : z ∈ K
    · exact Set.indicator_of_mem hk f
    · exact (Set.indicator_of_notMem hk f).trans (hzero z hz hk).symm
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf.contDiffAt (U.isOpen.mem_nhds hz)).congr_of_eventuallyEq
        ((U.isOpen.eventually_mem hz).mono he)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hKU (hs h)))
  exact ⟨⟨g, hg, hK.of_isClosed_subset (isClosed_tsupport g) hs, hs.trans hKU⟩, he, hs⟩


end LeanGeometry
