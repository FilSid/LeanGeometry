module

import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
import LeanGeometry.Ilmanen1995.ExcisedSliceExhaustion
import Mathlib.Util.AssertNoSorry

/-! # Monotone excision on the actual concentration set -/

namespace LeanGeometryTests.IlmanenExcisedSliceExhaustion

open LeanGeometry.Ilmanen1995 Filter MeasureTheory Metric Set Topology

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

-- Leave all radii available for later regularity constraints and test nesting
-- of the actual open domains with the whole family of closed balls removed.
example {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {ε : ℝ} {B : ℝ → ℝ} (hQ : HasCurvatureConcentrationSet S Λ N Q ε B)
    {cap : E → ℝ} (hcap : ∀ q ∈ Q, 0 < cap q) :
    ∃ (a b δ : ℕ → ℝ) (F : ℕ → Set E),
      (∀ n, ExcisedSliceBuffer Q cap (F n) (a n) (b n) (δ n)) ∧
      (∀ n, (Ioo (a n) (b n)).Nonempty ∧ (Ioo (δ n / 2) (δ n)).Nonempty) ∧
      ∀ (R : ℕ → ℝ) (r : ℕ → E → ℝ), (∀ n, R n ∈ Ioo (a n) (b n)) →
        (∀ n, ∀ q ∈ Q, r n q ∈ Ioo (δ n / 2) (δ n)) →
        StrictMono R ∧ Tendsto R atTop atTop ∧
        (∀ q ∈ Q, StrictAnti (fun n ↦ r n q) ∧ Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        Monotone (fun n ↦ ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
        ∀ K : Set E, IsCompact K → K ⊆ Qᶜ →
          ∀ᶠ n in atTop, K ⊆ ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q) := by
  obtain ⟨a,b,δ,F,h,hAB,hstep,ha,hδ⟩ := exists_excisedSliceBuffer_sequence
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hcap
  refine ⟨a,b,δ,F,h,fun n ↦ ⟨nonempty_Ioo.mpr (h n).lt,
    nonempty_Ioo.mpr (half_lt_self (h n).width_pos)⟩,?_⟩
  intro R r hR hr
  obtain ⟨hm,htop,hq,hK⟩ := excisedSlice_exhaustion hQ.2.2.2.1 hAB hstep ha hδ hR hr
  refine ⟨hm,htop,hq,?_,hK⟩
  intro m n hmn
  exact sdiff_subset_sdiff (ball_subset_ball (hm.monotone hmn))
    (iUnion₂_mono fun q hq' ↦ closedBall_subset_closedBall ((hq q hq').1.antitone hmn))

assert_no_sorry exists_excisedSliceBuffer_sequence
assert_no_sorry excisedSlice_exhaustion

end LeanGeometryTests.IlmanenExcisedSliceExhaustion
