module

import LeanGeometry.Ilmanen1995.SmallCurvatureScales
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSmallCurvatureScales

open LeanGeometry.Ilmanen1995
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E}
    {N Q K : Set E} {ε R : ℝ} {B : ℝ → ℝ}


example (hQ : HasCurvatureConcentrationSet S Λ N Q ε B) (hR : 0 < R)
    {p : E} (hp : p ∈ ball 0 R \ Q) :
    ∃ i₀ : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ ε / R ∧ Λ (ball p r) < ENNReal.ofReal (ε^2) ∧
      ∀ i ≥ i₀, (S i).curvatureEnergyMeasure (ball p r) < ENNReal.ofReal (ε^2) := by
  obtain ⟨b, hb, i₀, hi⟩ := hQ.small_scales hR isCompact_singleton (singleton_subset_iff.mpr hp)
  refine ⟨i₀, ?_⟩
  filter_upwards [hi] with r hr
  obtain ⟨_, hΛ, he⟩ := hr.2 p rfl
  exact ⟨hr.1.2, (measure_mono ball_subset_closedBall).trans_lt (hΛ.trans hb),
    fun i hle ↦ (measure_mono ball_subset_closedBall).trans_lt ((he i hle).trans hb)⟩

assert_no_sorry HasCurvatureConcentrationSet.small_scales

end LeanGeometryTests.IlmanenSmallCurvatureScales
