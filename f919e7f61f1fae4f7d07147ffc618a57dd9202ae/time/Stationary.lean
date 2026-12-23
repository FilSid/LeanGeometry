module
public import LeanGeometry.MeanCurvatureFlow.Brakke.Stationary
import Mathlib.Util.AssertNoSorry

open LeanGeometry.MeanCurvatureFlow.Brakke LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal

namespace TimeReview
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {I : Set ℝ}
  {V : Measure (E × OpenGA.Grassmannian E m)}

/-- A stationary integral varifold yields a flow without specifying any time witnesses.
It has positive total weight when nonzero. No total-mass bound is required. -/
theorem constant_flow (hm : 0 < m) (dim : Module.finrank ℝ E = m + 1)
    (hi : OrdConnected I) (int : IsIntegralOn univ V) (stat : IsStationaryOn univ V) :
    IsIntegralBrakkeFlowOn m univ I (fun _ ↦ weight V) ∧
      (V ≠ 0 → 0 < weight V univ) ∧ (∀ K : Set E, IsCompact K → weight V K < ⊤) := by
  have all_time : IsIntegralBrakkeFlowOn m univ univ (fun _ ↦ weight V) :=
    stationary_flow hm dim ordConnected_univ int stat
  refine ⟨all_time.mono hi (subset_univ _), ?_, ?_⟩
  · intro ne
    rw [weight_apply V MeasurableSet.univ, preimage_univ]
    exact Measure.measure_univ_pos.mpr ne
  · obtain ⟨_, _, h⟩ := all_time
    exact fun _ hK ↦ h.finite (mem_univ (0 : ℝ)) hK (subset_univ _)

#print axioms constant_flow
end TimeReview

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.stationary_flow
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.stationary_flow
