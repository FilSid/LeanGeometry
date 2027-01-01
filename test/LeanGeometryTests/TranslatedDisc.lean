module

import LeanGeometry.Analysis.TranslatedDisc
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Set Metric
open scoped Topology
assert_no_sorry exists_closedBall_eventually_ne_zero_sphere

example {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (0 : ℂ),
      (∀ t ∈ closedBall (0 : ℂ) r, y + t ∈ ball (0 : ℂ) ε) ∧
      ∀ t ∈ sphere (0 : ℂ) r, y + t ≠ 0 := by
  have hv : ∀ᶠ t : ℂ in 𝓝[≠] 0, id (0 + t • (1 : ℂ)) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (show t ≠ 0 from ht)
  simpa using exists_closedBall_eventually_ne_zero_sphere
    (ball_mem_nhds (0 : ℂ) hε) continuousOn_id hv

end LeanGeometry
