module

import LeanGeometry.Geometry.Complex.AnalyticLineNonvanishing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : E} {h : E → ℂ}
/-! ## Tests -/

example (hh : AnalyticAt ℂ h c) (hn : ¬ (∀ᶠ y in 𝓝 c, h y = 0)) (hc : h c = 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ᶠ t : ℂ in 𝓝[≠] 0, h (c + t • v) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_eventually_ne_zero_along_line_of_analyticAt hh hn
  refine ⟨v, ?_, hv⟩
  rintro rfl
  obtain ⟨t, ht⟩ := hv.exists
  exact ht (by simp [hc])

assert_no_sorry exists_eventually_ne_zero_along_line_of_analyticAt

end LeanGeometry
