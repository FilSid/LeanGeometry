module

import TauCeti.Analysis.InnerProductSpace.RangeProjection

open Filter Topology

noncomputable def design (t : ℝ) : ℝ →L[ℝ] ℝ := t • ContinuousLinearMap.id ℝ ℝ

noncomputable def minimumError (t : ℝ) : ℝ :=
  Metric.infDist 1 ((design t).range : Set ℝ)

theorem continuous_design : Continuous design := continuous_id.smul continuous_const

theorem minimumError_zero : minimumError 0 = 1 := by
  have hr : ((design 0).range : Set ℝ) = {0} := by
    ext x
    change (∃ y, design 0 y = x) ↔ x ∈ ({0} : Set ℝ)
    simp [design, eq_comm]
  rw [minimumError, hr, Metric.infDist_singleton, dist_zero_right, norm_one]

theorem minimumError_of_ne_zero {t : ℝ} (ht : t ≠ 0) : minimumError t = 0 := by
  apply Metric.infDist_zero_of_mem
  exact ⟨t⁻¹, by simp [design, ht]⟩

theorem not_continuousAt_minimumError : ¬ ContinuousAt minimumError 0 := by
  intro h
  have hc : Tendsto minimumError (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    rw [← minimumError_zero]
    exact h.continuousWithinAt
  have hz : Tendsto minimumError (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ ht ↦
      (minimumError_of_ne_zero ht).symm)
  exact one_ne_zero (tendsto_nhds_unique hc hz)

#print axioms continuous_design
#print axioms not_continuousAt_minimumError
