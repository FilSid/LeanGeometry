module
import LeanGeometry.Compat.Rectifiable.Cone
import TauCeti.MeasureTheory.Measure.Hausdorff

open LeanGeometry.GMT LeanGeometry.Compat MeasureTheory Filter Metric Set Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {M : Set E} {x : E} {P : OpenGA.Grassmannian E m}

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
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hr hδ))] with t (ht : t < min r δ)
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
