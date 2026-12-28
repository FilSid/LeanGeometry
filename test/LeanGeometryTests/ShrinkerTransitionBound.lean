module

import LeanGeometry.Analysis.TransitionBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry
open Filter Real Set
open scoped Topology ContDiff

example {t : ℝ} (ht : 1 < t) :
    deriv smoothTransition t = 0 := by
  exact deriv_smoothTransition_eq_zero_of_one_lt ht

assert_no_sorry LeanGeometry.deriv_smoothTransition_eq_zero_of_one_lt

example :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, deriv smoothTransition t ∈ Icc (0 : ℝ) M := by
  exact exists_deriv_smoothTransition_bound

assert_no_sorry LeanGeometry.exists_deriv_smoothTransition_bound
