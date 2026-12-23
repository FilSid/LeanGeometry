module
public import LeanGeometry.MeanCurvatureFlow.Brakke.Integral
import Mathlib.Util.AssertNoSorry

open LeanGeometry.MeanCurvatureFlow.Brakke LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal

namespace TimeReview
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ}
  {μ : ℝ → Measure E}

/-- The zero slice can be used for the full slice condition.
The choice of a plane on the empty set does not have to be supplied. -/
theorem empty_data (dim : Module.finrank ℝ E = m + 1) (domain : IsOpen U) :
    ∃ V : Measure (E × OpenGA.Grassmannian E m),
      IsIntegralOn U V ∧ weight V = 0 ∧ HasOrthogonalMeanCurvatureOn U V 0 :=
  ⟨0, empty_slice_integral dim domain, by simp [weight],
    hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryOn_zero domain)⟩

/-- Take one field for all compacts and times, without a global finite-mass premise. -/
theorem common_estimate (flow : IsIntegralBrakkeFlowOn m U I μ) :
    ∃ H : ℝ → E → E, Measurable (Function.uncurry H) ∧
    (∀ a b, Icc a b ⊆ I → ∀ K : Set E, IsCompact K → K ⊆ U →
       (∫⁻ t in Icc a b, ∫⁻ x in K, ENNReal.ofReal (1 + ‖H t x‖ ^ 2) ∂μ t) < ⊤) ∧
    ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ φ, IsTestOn U a b φ →
       SatisfiesInequality μ H a b φ := by
  obtain ⟨_, H, h⟩ := flow
  exact ⟨H, h.measurableCurvature,
    fun _ _ hab _ hK hKU ↦ h.mass_energy_lt_top hab hK hKU, h.test⟩

/-- An open ball, an open time ray, and a compact slab with both endpoints retained. -/
theorem open_ball_flow (hm : 0 < m) (dim : Module.finrank ℝ E = m + 1)
    (x : E) (r τ a b : ℝ) (lt : τ < a) :
    IsIntegralBrakkeFlowOn m (Metric.ball x r) (Icc a b) (fun _ ↦ 0) := by
  have h : IsIntegralBrakkeFlowOn m (Metric.ball x r) (Ioi τ) (fun _ ↦ 0) :=
    zero_flow hm dim Metric.isOpen_ball ordConnected_Ioi
  exact h.mono ordConnected_Icc (fun _ ht ↦ lt.trans_le ht.1)

#print axioms common_estimate
#print axioms empty_data
#print axioms open_ball_flow
end TimeReview

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.mass_energy_lt_top
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.mass_energy_lt_top

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.empty_slice_integral
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.empty_slice_integral

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.zero_flow
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.zero_flow
