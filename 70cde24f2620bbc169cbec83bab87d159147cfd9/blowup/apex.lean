module

import LeanGeometry.Compat.Rectifiable.Cone

open Filter MeasureTheory Metric Set Topology LeanGeometry.GMT

-- The non-strict cone in GMT-stack has the apex. Even at a genuine zero-plane
-- tangent, every such cone in every positive closed ball has mass one.
example :
    ∃ P : OpenGA.Grassmannian ℝ 0,
      HasUnitTangentAt (P.plane : Set ℝ) 0 P ∧
      IsApproximateTangentPlaneAt 0 (P.plane : Set ℝ) 0 P.plane ∧
      ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r →
        μHE[0] {y ∈ (P.plane : Set ℝ) ∩ closedBall 0 r |
          ε * dist y 0 ≤ infDist (y - 0) (P.plane : Set ℝ)} = 1 := by
  let P : OpenGA.Grassmannian ℝ 0 := ⟨⊥, by simp⟩
  have h := hasUnitTangentAt_plane (P := P) P.plane.zero_mem
  refine ⟨P, h, isApproximateTangentPlaneAt_submodule P.plane P.finrank_plane P.plane.zero_mem,
    fun ε _ r hr ↦ ?_⟩
  have he : {y ∈ (P.plane : Set ℝ) ∩ closedBall 0 r |
      ε * dist y 0 ≤ infDist (y - 0) (P.plane : Set ℝ)} = {0} := by
    ext y
    constructor
    · exact fun hy ↦ hy.1.1
    · intro hy
      rw [show y = 0 from hy]
      refine ⟨⟨P.plane.zero_mem, mem_closedBall_self hr.le⟩, ?_⟩
      rw [dist_self, mul_zero]
      exact infDist_nonneg
  rw [he, Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
