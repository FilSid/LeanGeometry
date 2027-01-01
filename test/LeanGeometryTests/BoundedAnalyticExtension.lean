module

import LeanGeometry.Geometry.Complex.BoundedAnalyticExtension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Topology

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {c : E} {h a : E → ℂ} {M : ℝ} (hh : AnalyticAt ℂ h c) (ha : AnalyticAt ℂ a c)
    (hn : ¬ (∀ᶠ y in 𝓝 c, h y = 0))
    (hb : ∀ᶠ y in 𝓝 c, h y ≠ 0 → ‖a y / h y‖ ≤ M) :
    ∃ F : E → ℂ, AnalyticAt ℂ F c ∧ ∀ᶠ y in 𝓝 c, a y = F y * h y := by
  obtain ⟨F, hF, he, -⟩ := exists_analyticAt_of_bounded_off_zero (f := fun y ↦ a y / h y)
    (M := M) hh hn (by
      filter_upwards [ha.eventually_analyticAt, hh.eventually_analyticAt, hb] with y hy hy' hyb he
      exact ⟨hy.div hy' he, hyb he⟩)
  refine ⟨F, hF, eventuallyEq_of_analyticAt_of_eq_off_zero hh hn ha (hF.mul hh) ?_⟩
  filter_upwards [he] with y hy he
  exact ((eq_div_iff he).mp (hy he)).symm

assert_no_sorry exists_analyticAt_of_bounded_off_zero

end LeanGeometry
