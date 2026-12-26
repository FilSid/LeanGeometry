module

import LeanGeometry.Bridges.Rectifiable.Cone
import LeanGeometry.GMT.Rectifiable.HalfPlane
import Mathlib.Util.AssertNoSorry
import TauCeti.MeasureTheory.Measure.Hausdorff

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

-- In dimension zero, local finiteness isolates the possible atom.
-- PaperLib uses a strict exterior inequality, so the apex is excluded.
example (h : HasUnitTangentAt M x P) :
    IsApproximateTangentPlaneAt m M x P.plane := by
  rcases m.eq_zero_or_pos with rfl | hm
  · obtain ⟨s, hs, hs'⟩ := h.2.1
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    have hf := (measure_mono hrs).trans_lt hs'
    rw [Measure.restrict_apply measurableSet_closedBall,
      Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
      Measure.count_apply_lt_top] at hf
    have hu : ((closedBall x r ∩ M) \ {x})ᶜ ∈ 𝓝 x :=
      (hf.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
    obtain ⟨δ, hδ, hδu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
    refine ⟨P.finrank_plane, ?_, fun ε hε ↦ ?_⟩
    · rw [h.closedBall_density_one.limsup_eq]
      exact zero_lt_one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hr hδ))]
      with t (ht : t < min r δ)
    have he : {z ∈ M ∩ closedBall x t | ε * dist z x < infDist (z - x) (P.plane : Set E)} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨⟨hz, hz'⟩, hlt⟩
      have hzx : z = x := by
        by_contra hne
        exact hδu (closedBall_subset_closedBall (le_of_lt (lt_min_iff.mp ht).2) hz')
          ⟨⟨closedBall_subset_closedBall (le_of_lt (lt_min_iff.mp ht).1) hz', hz⟩, hne⟩
      rw [hzx, sub_self, dist_self, mul_zero,
        infDist_zero_of_mem (show (0 : E) ∈ (P.plane : Set E) from P.plane.zero_mem)] at hlt
      exact lt_irrefl _ hlt
    rw [he, measure_empty, ENNReal.zero_div]
  · exact approximateTangentPlaneAt_of_unit hm h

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
