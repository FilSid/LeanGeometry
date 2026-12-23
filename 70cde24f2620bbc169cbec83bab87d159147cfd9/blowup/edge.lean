module

import LeanGeometry.GMT.Rectifiable.HalfPlane
import LeanGeometry.Compat.Rectifiable.Cone

open Filter MeasureTheory Metric Set Topology LeanGeometry.GMT
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {P : OpenGA.Grassmannian E m} {v : E}

-- Check the exact closed-ball density as well as the weaker limsup threshold.
-- Equality with the open-ball ratio is justified only here, for this particular measure.
example (hv : v ∈ P.plane) (hne : v ≠ 0) :
    Tendsto (fun r : ℝ ↦ μHE[m] (halfPlane P v ∩ closedBall 0 r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    IsApproximateTangentPlaneAt m (halfPlane P v) 0 P.plane ∧
    ∀ Q : OpenGA.Grassmannian E m, ∀ θ : ℝ,
      ¬ HasFlatTangentAt (μHE[m].restrict (halfPlane P v)) 0 Q θ := by
  have ht : Tendsto (fun r : ℝ ↦ μHE[m] (halfPlane P v ∩ closedBall 0 r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    apply (hasDensityAt_halfPlane hv hne).congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hs : (μHE[m].restrict (P.plane : Set E)) (sphere 0 r) = 0 := by
      have hi : Isometry (Subtype.val : P.plane → E) := isometry_subtype_coe
      rw [restrict_plane_eq_map_volume, Measure.map_apply hi.continuous.measurable
        isClosed_sphere.measurableSet]
      change volume (Subtype.val ⁻¹' sphere ((0 : P.plane) : E) r) = 0
      rw [hi.preimage_sphere, Measure.addHaar_sphere_of_ne_zero volume _ hr.ne']
    have hsub : halfPlane P v ⊆ (P.plane : Set E) := fun _ h ↦ h.1
    have hz : (μHE[m].restrict (halfPlane P v)) (closedBall 0 r \ ball 0 r) = 0 := by
      rw [closedBall_sdiff_ball]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_mono_set _ hsub _).trans hs.le)
    rw [massRatio, measure_eq_measure_of_null_sdiff ball_subset_closedBall hz,
        Measure.restrict_apply measurableSet_closedBall, inter_comm, Measure.addHaar_closedBall volume _ hr.le,
        finrank_euclideanSpace_fin, mul_comm]
  refine ⟨ht, ⟨P.finrank_plane, ?_, ?_⟩, fun _ _ ↦ not_hasFlatTangentAt_halfPlane hv hne⟩
  · rw [ht.limsup_eq]
    norm_num
  intro ε hε
  refine tendsto_const_nhds.congr fun r ↦ ?_
  have he : {y ∈ halfPlane P v ∩ closedBall 0 r |
      ε * dist y 0 < infDist (y - 0) (P.plane : Set E)} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨⟨hy, _⟩, hout⟩
    have himp : y ∈ {z ∈ halfPlane P v | ε * ‖z‖ < ‖z - P.projection z‖} := by
      refine ⟨hy, ?_⟩
      simpa only [OpenGA.Grassmannian.projection, sub_zero, ← dist_eq_norm,
        Submodule.dist_starProjection_eq_infDist, dist_zero_right] using hout
    rw [halfPlane_outsideCone_eq_empty P v hε] at himp
    exact himp
  rw [he, measure_empty, ENNReal.zero_div]
