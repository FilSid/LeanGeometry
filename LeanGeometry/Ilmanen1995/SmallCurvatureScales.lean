module

public import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration

/-! # The small-curvature scales in Step 2 of Theorem 1

In (22) the same radius is needed in the bound on the shrinker drift,
the limit measure, and all sufficiently late slices. Use closed balls
and keep the compact-uniform slack when passing to smaller radii.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E}
    {N Q K : Set E} {ε R : ℝ} {B : ℝ → ℝ}

/-- Every sufficiently small scale works on all of a compact set with
one upper bound for the energies and one tail of the original sequence. -/
public theorem HasCurvatureConcentrationSet.small_scales
    (hQ : HasCurvatureConcentrationSet S Λ N Q ε B) (hR : 0 < R)
    (hK : IsCompact K) (hsub : K ⊆ ball 0 R \ Q) :
    ∃ b < ENNReal.ofReal (ε^2), ∃ i₀ : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ∈ Ioc 0 (ε/R) ∧ ∀ p ∈ K, closedBall p r ⊆ ball 0 R \ Q ∧
        Λ (closedBall p r) < b ∧
        ∀ i ≥ i₀, (S i).curvatureEnergyMeasure (closedBall p r) < b := by
  obtain ⟨s, hs, hle, b, hb, hl, hu⟩ := hQ.2.2.2.2.2.2 R hR K hK hsub
  obtain ⟨i₀, hi⟩ := eventually_atTop.mp hu
  refine ⟨b, hb, i₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  refine ⟨⟨hr.1, hr.2.le.trans hle⟩, fun p hp ↦ ?_⟩
  have h : closedBall p r ⊆ closedBall p s := closedBall_subset_closedBall hr.2.le
  exact ⟨h.trans (hl p hp).1, (measure_mono h).trans_lt (hl p hp).2,
    fun i hle ↦ (measure_mono h).trans_lt (hi i hle p hp)⟩

end LeanGeometry.Ilmanen1995
