import LeanGeometry.GMT.Rectifiable.Density

open LeanGeometry.GMT Filter MeasureTheory Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- A single point of any plane realizes the hypothesis, even when m is zero.
-- Keep both prelimit numerators distinct. No spherical nullity of the original
-- measure is added to the result.
example (P : OpenGA.Grassmannian E m) (x : E) (hx : x ∈ P.plane) :
    lowerDensity m (μHE[m].restrict (P.plane : Set E)) x = 1 ∧
    upperDensity m (μHE[m].restrict (P.plane : Set E)) x = 1 ∧
    Tendsto (fun r ↦ μHE[m] ((P.plane : Set E) ∩ ball x r) /
      volume (ball (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r ↦ μHE[m] ((P.plane : Set E) ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 1) := by
  have h := hasUnitTangentAt_plane (P := P) hx
  have hd := h.hasDensityAt
  refine ⟨hd.lowerDensity_eq, hd.upperDensity_eq, ?_, h.closedBall_density_one⟩
  unfold HasDensityAt at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [massRatio, Measure.restrict_apply measurableSet_ball, Set.inter_comm,
    Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace_fin, mul_comm]
