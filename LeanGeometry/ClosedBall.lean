module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace LeanGeometry

/-- Two points in a closed ball of radius `r` are at distance at most `2 * r`. -/
public theorem dist_le_two_mul_of_mem_closedBall {X : Type*} [PseudoMetricSpace X]
    {c x y : X} {r : ℝ} (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) :
    dist x y ≤ 2 * r := calc
  dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
  _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)
  _ = 2 * r := (two_mul r).symm

end LeanGeometry

#print axioms LeanGeometry.dist_le_two_mul_of_mem_closedBall
