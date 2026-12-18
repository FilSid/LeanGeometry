module

import LeanGeometry.Compat.Rectifiable.Cone
import LeanGeometry.GMT.Rectifiable.HalfPlane
import Mathlib.Util.AssertNoSorry

/-! # Density and the cone condition from a single tangent hypothesis -/

open LeanGeometry.GMT LeanGeometry.Compat MeasureTheory Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {M : Set E} {x : E} {P : OpenGA.Grassmannian E m}

example (h : HasUnitTangentAt M x P) : HasDensityAt m (μHE[m].restrict M) x 1 :=
  h.hasDensityAt

example (h : HasUnitTangentAt M x P) :
    Tendsto (fun r ↦ μHE[m] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 1) :=
  h.closedBall_density_one

example (hm : 0 < m) (h : HasUnitTangentAt M x P) :
    IsApproximateTangentPlaneAt m M x P.plane :=
  approximateTangentPlaneAt_of_unit hm h

example (hx : x ∈ P.plane) :
    HasDensityAt m (μHE[m].restrict (P.plane : Set E)) x 1 :=
  (hasUnitTangentAt_plane hx).hasDensityAt

-- PaperLib's exact predicate holds at the edge, even with closed balls.
-- The reverse pointwise implication therefore fails.
example {v : E} (hv : v ∈ P.plane) (hne : v ≠ 0) :
    IsApproximateTangentPlaneAt m (halfPlane P v) 0 P.plane ∧
      ¬ HasUnitTangentAt (halfPlane P v) 0 P := by
  refine ⟨⟨P.finrank_plane, ?_, ?_⟩, not_hasFlatTangentAt_halfPlane hv hne⟩
  · have h := (hasDensityAt_halfPlane hv hne).upperDensity_eq
    have hpos : 0 < upperDensity m (μHE[m].restrict (halfPlane P v)) 0 := by
      rw [h]
      norm_num
    refine lt_of_lt_of_le hpos ?_
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [massRatio, Measure.restrict_apply measurableSet_ball, inter_comm,
      Measure.addHaar_closedBall volume _ hr.le, finrank_euclideanSpace_fin, mul_comm]
    apply ENNReal.div_le_div_right
    apply measure_mono
    exact fun _ hy ↦ ⟨hy.1, ball_subset_closedBall hy.2⟩
  · intro ε hε
    refine tendsto_const_nhds.congr fun r ↦ ?_
    have hempty : {z ∈ halfPlane P v ∩ closedBall 0 r |
        ε * dist z 0 < infDist (z - 0) (P.plane : Set E)} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨⟨hz, _⟩, h⟩
      rw [sub_zero, infDist_zero_of_mem hz.1] at h
      exact (mul_nonneg hε.le dist_nonneg).not_gt h
    rw [hempty, measure_empty, ENNReal.zero_div]

assert_no_sorry LeanGeometry.GMT.restrict_plane_eq_map_volume
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.tendsto_massRatio_of_null_frontier
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.closedBall_density_one
assert_no_sorry LeanGeometry.Compat.approximateTangentPlaneAt_of_unit
