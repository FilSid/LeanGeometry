module

import LeanGeometry.MeanCurvatureFlow.Brakke.Examples.Plane
import LeanGeometry.Compat.Brakke.PaperLib

open LeanGeometry.Compat LeanGeometry.MeanCurvatureFlow MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) {a τ : ℝ} (ha : a < τ) :
    let ν := (μHE[m] : Measure E).restrict (P.plane : Set E)
    MeasureTheory.IsIntegralBrakkeFlowOn m (Icc a τ) ((Iio τ).indicator fun _ ↦ ν) ∧
      ¬ Brakke.IsIntegralBrakkeFlowOn m univ (Icc a τ) ((Ici τ).indicator fun _ ↦ ν) :=
  ⟨toPaperLib_brakke (Brakke.disappearing_plane hm hd P ordConnected_Icc τ),
    Brakke.not_appearing_plane P ha Subset.rfl⟩
