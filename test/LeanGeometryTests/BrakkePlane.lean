module

import LeanGeometry.MeanCurvatureFlow.Brakke.Examples.Plane
import Mathlib.Util.AssertNoSorry

/-! Compare loss and creation at the last endpoint of the very same slab. -/

open LeanGeometry.MeanCurvatureFlow.Brakke MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (P : OpenGA.Grassmannian E m)
    {a τ : ℝ} (ha : a < τ) :
    let ν := (μHE[m] : Measure E).restrict (P.plane : Set E)
    IsIntegralBrakkeFlowOn m univ (Icc a τ) ((Iio τ).indicator fun _ ↦ ν) ∧
    ¬ IsIntegralBrakkeFlowOn m univ (Icc a τ) ((Ici τ).indicator fun _ ↦ ν) :=
  ⟨disappearing_plane hm hd P ordConnected_Icc τ, not_appearing_plane P ha Subset.rfl⟩

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.stationary_flow
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.disappearing_plane
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.not_appearing_plane
