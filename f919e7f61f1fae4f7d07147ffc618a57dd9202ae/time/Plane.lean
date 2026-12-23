module
public import LeanGeometry.MeanCurvatureFlow.Brakke.Stationary
public import LeanGeometry.MeanCurvatureFlow.Brakke.MassDrop
public import LeanGeometry.Compat.Varifold.Plane
import Mathlib.Util.AssertNoSorry

open LeanGeometry.MeanCurvatureFlow.Brakke LeanGeometry.GMT.Varifold LeanGeometry.Compat
open MeasureTheory Set

namespace TimeReview
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {a b : ℝ}

/-- On the same closed slab a nonzero plane may be retained or dropped exactly at b.
The histories agree before b and are a.e. equal on the slab. -/
theorem unequal_endpoint (hm : 0 < m) (dim : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (lt : a < b) :
    ∃ μ ν : ℝ → Measure E, IsIntegralBrakkeFlowOn m univ (Icc a b) μ ∧
      IsIntegralBrakkeFlowOn m univ (Icc a b) ν ∧
      μ =ᵐ[volume.restrict (Icc a b)] ν ∧ μ a = ν a ∧
      μ a = weight (planeVarifold P) ∧ μ b ≠ 0 ∧ ν b = 0 := by
  have flow : IsIntegralBrakkeFlowOn m univ (Icc a b)
      (fun _ ↦ weight (planeVarifold P)) :=
    stationary_flow hm dim ordConnected_Icc
      (isIntegralOn_planeVarifold P) (isStationaryOn_planeVarifold P)
  refine ⟨_, _, flow, flow.drop b, ?_, (indicator_of_mem (show a ∈ Iio b from lt) (fun _ ↦ weight (planeVarifold P))).symm,
    rfl, ?_, by simp⟩
  · rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact (indicator_of_mem (show t ∈ Iio b from ht.2) (fun _ ↦ weight (planeVarifold P))).symm
  · apply Measure.measure_univ_pos.mp
    rw [weight_apply _ MeasurableSet.univ, preimage_univ]
    exact Measure.measure_univ_pos.mpr (planeVarifold_ne_zero P)

#print axioms unequal_endpoint
end TimeReview
