module

import LeanGeometry.GMT.Rectifiable.Density

open Filter MeasureTheory Metric Set Topology LeanGeometry.GMT
open scoped CompactlySupported ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {P : OpenGA.Grassmannian E m} {x : E} {M : Set E}

-- Begin with compact test limits, no Borel or rectifiability hypothesis on M.
example (hfin : ∃ U ∈ 𝓝 x, (μHE[m].restrict M) U < ⊤)
    (ht : ∀ φ : C_c(E, ℝ), Tendsto (fun r : ℝ ↦
      (r ^ m)⁻¹ * ∫ y in M, φ (r⁻¹ • (y - x)) ∂μHE[m]) (𝓝[>] 0)
      (𝓝 (∫ y in (P.plane : Set E), φ y ∂μHE[m]))) :
    Tendsto (fun r : ℝ ↦ μHE[m] (M ∩ ball x r) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * ENNReal.ofReal (r ^ m)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ μHE[m] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 1) := by
  have h : HasUnitTangentAt M x P :=
    ⟨zero_lt_one, hfin, fun φ ↦ by simpa only [one_mul] using ht φ⟩
  refine ⟨?_, h.closedBall_density_one⟩
  apply h.hasDensityAt.congr'
  filter_upwards with r
  rw [massRatio, Measure.restrict_apply measurableSet_ball, inter_comm]

-- Check the actual target on an arbitrary normalized continuity window.
example (h : HasUnitTangentAt M x P) {A : Set E} (ha : MeasurableSet A)
    (hbound : A ⊆ closedBall (0 : E) 1) (hnull : μHE[m] (frontier A ∩ P.plane) = 0) :
    Tendsto (fun r : ℝ ↦ μHE[m] (M ∩ {y | r⁻¹ • (y - x) ∈ A}) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0)
      (𝓝 (μHE[m] (A ∩ P.plane) / volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))) := by
  rw [← Measure.restrict_apply ha]
  refine h.tendsto_massRatio_of_null_frontier ha hbound ?_
  rwa [Measure.restrict_apply isClosed_frontier.measurableSet]

-- A non-ball window. The rescaling of the mass at just x vanishes for m > 0.
example (hm : 0 < m) (h : HasUnitTangentAt M x P) :
    Tendsto (fun r : ℝ ↦ μHE[m] (M ∩ {x}) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial P.plane := Module.finrank_pos_iff.mp (by rw [P.finrank_plane]; exact hm)
  have hzero : μHE[m].restrict (P.plane : Set E) {0} = 0 := by
    rw [restrict_plane_eq_map_volume, Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    exact measure_mono_null (fun y hy ↦ show y ∈ ({0} : Set P.plane) from Subtype.ext hy)
      (measure_singleton _)
  have hs := h.tendsto_massRatio_of_null_frontier (measurableSet_singleton (0 : E))
    (singleton_subset_iff.mpr (mem_closedBall_self zero_le_one))
    (measure_mono_null (frontier_subset_iff_isClosed.mpr isClosed_singleton) hzero)
  rw [hzero, ENNReal.zero_div] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have heq : (fun y ↦ r⁻¹ • (y - x)) ⁻¹' ({0} : Set E) = {x} := by
    ext y
    simp [hr.ne', sub_eq_zero]
  rw [heq]

-- At dimension zero both ball ratios still tend to one for an actual one-point plane.
example {Q : OpenGA.Grassmannian ℝ 0} :
    lowerDensity 0 (μHE[0].restrict (Q.plane : Set ℝ)) 0 = 1 ∧
    Tendsto (fun r : ℝ ↦ μHE[0] ((Q.plane : Set ℝ) ∩ closedBall 0 r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r)) (𝓝[>] 0) (𝓝 1) := by
  have h := hasUnitTangentAt_plane (P := Q) Q.plane.zero_mem
  exact ⟨h.hasDensityAt.lowerDensity_eq, h.closedBall_density_one⟩

#print axioms LeanGeometry.GMT.HasUnitTangentAt.tendsto_massRatio_of_null_frontier
#print axioms LeanGeometry.GMT.HasUnitTangentAt.hasDensityAt
#print axioms LeanGeometry.GMT.HasUnitTangentAt.closedBall_density_one

-- The singleton window really can charge its frontier at dimension zero.
example (Q : OpenGA.Grassmannian ℝ 0) :
    μHE[0].restrict (Q.plane : Set ℝ) (frontier ({0} : Set ℝ)) = 1 := by
  rw [isClosed_singleton.frontier_eq, interior_singleton, sdiff_empty,
      Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr Q.plane.zero_mem),
      Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
