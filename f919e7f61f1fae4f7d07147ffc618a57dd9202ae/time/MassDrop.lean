module
public import LeanGeometry.MeanCurvatureFlow.Brakke.MassDrop
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Util.AssertNoSorry

open LeanGeometry.MeanCurvatureFlow.Brakke MeasureTheory Set
open scoped Topology ContDiff

namespace TimeReview

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ}
  {μ : ℝ → Measure E} {a b : ℝ}

/-- Probe the right endpoint by a ramp. It vanishes at the left endpoint
and is negative at the spatial centre before the slab. -/
theorem endpoint_zero (flow : IsIntegralBrakkeFlowOn m U I μ)
    (lt : a < b) (within : Icc a b ⊆ I) (empty : ∀ t ∈ Ico a b, μ t = 0) :
    μ b = 0 := by
  have flow' := flow
  obtain ⟨V, H, h⟩ := flow'
  by_contra ne
  have hU : 0 < μ b U := by
    have bound := measure_union_le (μ := μ b) U Uᶜ
    rw [union_compl_self, h.outside b (within (right_mem_Icc.mpr lt.le)), add_zero] at bound
    exact (Measure.measure_univ_pos.mpr ne).trans_le bound
  obtain ⟨x, hx, hs⟩ := Measure.nonempty_inter_support_of_pos hU
  obtain ⟨g, sub, cpt, diff, unit, gx⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (h.domain.mem_nhds hx)
  let φ : E × ℝ → ℝ := fun p ↦ (p.2 - a) * g p.1
  have negative : φ (x, a - 1) < 0 := by simp [φ, gx]
  have hp : IsTestOn U a b φ := by
    refine ⟨?_, tsupport g, cpt.isCompact, sub, ?_⟩
    · intro p hp
      exact ⟨((contDiff_snd.sub contDiff_const).mul (diff.comp contDiff_fst)).contDiffAt,
        mul_nonneg (sub_nonneg.mpr hp.2.1) (unit (mem_range_self _)).1⟩
    · intro t _ y _ hy
      simp only [φ, image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have le : (∫ y, φ (y, b) ∂μ b) ≤ 0 := flow.no_creation lt within empty hp
  have hi := (h.test a b lt.le within φ hp).2.1
  have nn : 0 ≤ fun y ↦ φ (y,b) :=
    fun y ↦ mul_nonneg (sub_nonneg.mpr lt.le) (unit (mem_range_self _)).1
  have cont : Continuous (fun y ↦ φ (y,b)) := diff.continuous.const_mul (b - a)
  have pos : 0 < φ (x,b) := by simpa only [φ, gx, mul_one] using sub_pos.mpr lt
  have supp : Function.support (fun y ↦ φ (y,b)) ∈ 𝓝 x :=
    (isOpen_ne_fun cont continuous_const).mem_nhds pos.ne'
  exact ((integral_pos_iff_support_of_nonneg nn hi).mpr
    ((Measure.mem_support_iff_forall x).mp hs _ supp)).not_ge le

/-- Intersect two arbitrary drop times and evaluate the actual endpoint. -/
theorem double_drop (flow : IsIntegralBrakkeFlowOn m U I μ) (s t : ℝ) :
    IsIntegralBrakkeFlowOn m U I ((Iio (min s t)).indicator μ) ∧
    ((Iio (min s t)).indicator μ) (min s t) = 0 := by
  have rule : (Iio t).indicator ((Iio s).indicator μ) = (Iio (min s t)).indicator μ := by
    funext r
    by_cases h : r < t <;> by_cases k : r < s <;> simp [lt_min_iff, h, k]
  exact ⟨rule ▸ (flow.drop s).drop t, by simp⟩

#print axioms endpoint_zero
#print axioms double_drop
end TimeReview

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.no_creation
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.no_creation
