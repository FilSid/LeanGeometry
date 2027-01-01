module

import LeanGeometry.LinearAlgebra.FiniteSumSeparation
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

assert_no_sorry sum_ne_sum_of_mem_range_of_notMem_range

example {H X : Type*} [Group H] [Fintype H] [MulAction H X] [DecidableEq X]
    (x y : X) (h : x ∉ MulAction.orbit H y) :
    (∑ g : H, if g • x = x then (1 : ℂ) else 0) ≠
      ∑ g : H, if g • y = x then (1 : ℂ) else 0 := by
  refine sum_ne_sum_of_mem_range_of_notMem_range (fun g : H ↦ g • x) (fun g ↦ g • y)
    x (fun z ↦ if z = x then 1 else 0) (MulAction.mem_orbit_self x) h ?_ ?_ ?_
  · simp
  · exact fun _ hn ↦ ite_eq_right hn
  · exact fun _ hn ↦ ite_eq_right hn

end LeanGeometry
