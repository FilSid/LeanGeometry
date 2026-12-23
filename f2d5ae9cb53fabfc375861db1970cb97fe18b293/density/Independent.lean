import LeanGeometry.GMT.Density.Basic

open LeanGeometry.GMT Filter MeasureTheory Metric Topology
open scoped ENNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  (m : ℕ) (μ : Measure E) (x : E) (d : ℝ≥0∞)

-- The whole normalizer, for any ambient space, agrees with actual m-volume.
example (z : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    massRatio m μ x r = μ {y | dist y x < r} / volume (ball z r) := by
  rw [Measure.addHaar_ball_of_pos volume z hr, finrank_euclideanSpace_fin, mul_comm]
  rfl

-- Closed Euclidean denominator is legitimate with the same open numerator.
example {r : ℝ} (hr : 0 < r) :
    massRatio m μ x r =
    μ (ball x r) / volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r) := by
  rw [Measure.addHaar_closedBall volume _ hr.le, finrank_euclideanSpace_fin, mul_comm]
  rfl

example : lowerDensity m μ x = liminf (massRatio m μ x) (𝓝[>] (0 : ℝ)) := rfl
example : upperDensity m μ x = limsup (massRatio m μ x) (𝓝[>] (0 : ℝ)) := rfl
example : HasDensityAt m μ x d ↔ Tendsto (massRatio m μ x) (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl
example : liminf (massRatio m μ x) (𝓝[>] 0) ≤ limsup (massRatio m μ x) (𝓝[>] 0) :=
  lowerDensity_le_upperDensity m μ x

-- The reverse implication is a client application of Mathlib.
example : HasDensityAt m μ x d ↔ lowerDensity m μ x = d ∧ upperDensity m μ x = d :=
  ⟨fun h ↦ ⟨h.lowerDensity_eq, h.upperDensity_eq⟩,
    fun h ↦ tendsto_of_liminf_eq_limsup h.1 h.2⟩

example (r : ℝ) : massRatio m 0 x r = 0 ∧ HasDensityAt m 0 x 0 :=
  ⟨massRatio_zero m x r, hasDensityAt_zero m x⟩

example (z : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    massRatio m volume z r = 1 ∧ HasDensityAt m volume z 1 :=
  ⟨massRatio_volume z hr, hasDensityAt_volume z⟩

example : HasDensityAt 0 volume (0 : EuclideanSpace ℝ (Fin 0)) 1 ∧
    HasDensityAt 0 0 (0 : EuclideanSpace ℝ (Fin 0)) 0 :=
  ⟨hasDensityAt_volume _, hasDensityAt_zero _ _⟩

private theorem unit_zero : volume (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) = 1 := by
  rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_ball_self one_pos)]

example : HasDensityAt 0 (Measure.dirac x) x 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [massRatio, Measure.dirac_apply_of_mem (mem_ball_self hr), unit_zero, pow_zero,
    ENNReal.ofReal_one, one_mul, div_one]

-- A finite unit atom at its center has infinite density for every m > 0.
example (hm : 0 < m) :
    HasDensityAt m (Measure.dirac x) x ∞ ∧ lowerDensity m (Measure.dirac x) x = ∞ ∧
      upperDensity m (Measure.dirac x) x = ∞ := by
  have hd : HasDensityAt m (Measure.dirac x) x ∞ := by
    let w := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    have hw : w ≠ ∞ := measure_ball_lt_top.ne
    have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.2 nhdsWithin_le_nhds
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hr.pow m)) (.inr hw)
    rw [zero_pow hm.ne', ENNReal.ofReal_zero, mul_zero] at h
    have hi := ENNReal.Tendsto.const_div (a := 1) h (.inl ENNReal.zero_ne_top)
    rw [ENNReal.div_zero one_ne_zero] at hi
    refine hi.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr' : 0 < r)
    rw [massRatio, Measure.dirac_apply_of_mem (mem_ball_self hr')]
  exact ⟨hd, hd.lowerDensity_eq, hd.upperDensity_eq⟩

-- A point exactly on the sphere separates the two fixed-radius conventions.
example : massRatio 0 (Measure.dirac (1 : ℝ)) 0 1 = 0 ∧
    Measure.dirac (1 : ℝ) (closedBall 0 1) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) = 1 := by
  have ho : (1 : ℝ) ∉ ball (0 : ℝ) 1 := by simp [mem_ball]
  have hc : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by simp [mem_closedBall]
  constructor
  · rw [massRatio, Measure.dirac_apply, Set.indicator_of_notMem ho, ENNReal.zero_div]
  · rw [Measure.dirac_apply_of_mem hc, Measure.addHaar_unitClosedBall_eq_addHaar_unitBall,
      unit_zero, div_one]

-- Infinite mass itself is preserved, including dimension zero.
example : HasDensityAt 0 ((∞ : ℝ≥0∞) • Measure.dirac x) x ∞ := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [massRatio, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_ball_self hr),
    unit_zero, pow_zero, ENNReal.ofReal_one, one_mul, div_one, mul_one]

-- A totalized radius-zero ratio cannot be used to evaluate the right limit.
example : massRatio 0 volume (0 : EuclideanSpace ℝ (Fin 0)) 0 = 0 ∧
    upperDensity 0 volume (0 : EuclideanSpace ℝ (Fin 0)) = 1 := by
  refine ⟨?_, (hasDensityAt_volume _).upperDensity_eq⟩
  rw [massRatio, ball_zero, measure_empty, ENNReal.zero_div]

#print axioms LeanGeometry.GMT.massRatio
#print axioms LeanGeometry.GMT.lowerDensity
#print axioms LeanGeometry.GMT.upperDensity
#print axioms LeanGeometry.GMT.HasDensityAt
#print axioms LeanGeometry.GMT.lowerDensity_le_upperDensity
#print axioms LeanGeometry.GMT.HasDensityAt.lowerDensity_eq
#print axioms LeanGeometry.GMT.HasDensityAt.upperDensity_eq
#print axioms LeanGeometry.GMT.massRatio_zero
#print axioms LeanGeometry.GMT.hasDensityAt_zero
#print axioms LeanGeometry.GMT.massRatio_volume
#print axioms LeanGeometry.GMT.hasDensityAt_volume
