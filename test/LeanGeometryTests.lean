module

import LeanGeometry
import Mathlib.Util.AssertNoSorry

/-! Check the two baseline declarations through the library's public entry point. -/

example (p : ℤ × ℤ) : (Int.pred (Int.succ p.1), p.2) = p :=
  LeanGeometry.undoUnitHorizontalTranslation p

example {X : Type*} [PseudoMetricSpace X] {c x y : X} {r : ℝ}
    (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) :
    dist x y ≤ 2 * r :=
  LeanGeometry.dist_le_two_mul_of_mem_closedBall hx hy

assert_no_sorry LeanGeometry.undoUnitHorizontalTranslation
assert_no_sorry LeanGeometry.dist_le_two_mul_of_mem_closedBall
