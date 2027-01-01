module

import LeanGeometry.Geometry.Complex.AnalyticGermCancellation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : E} {h f g : E → ℂ}
    (hh : AnalyticAt ℂ h c) (hn : ¬ (∀ᶠ y in 𝓝 c, h y = 0))
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c)

include hh hn hf hg

example (he : h * f =ᶠ[𝓝 c] h * g) : f =ᶠ[𝓝 c] g := by
  apply eventuallyEq_of_analyticAt_of_eq_off_zero hh hn hf hg
  filter_upwards [he] with y hy
  exact fun hne ↦ mul_left_cancel₀ hne hy

example (he : ∀ᶠ y in 𝓝 c, h y ≠ 0 → f y / h y = g y / h y) : f =ᶠ[𝓝 c] g := by
  apply eventuallyEq_of_analyticAt_of_eq_off_zero hh hn hf hg
  filter_upwards [he] with y hy
  exact fun hne ↦ (div_left_inj₀ hne).mp (hy hne)

assert_no_sorry eventuallyEq_of_analyticAt_of_eq_off_zero

end LeanGeometry
