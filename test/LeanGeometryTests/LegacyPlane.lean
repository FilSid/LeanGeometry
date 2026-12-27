module

import LeanGeometry.Compat.Varifold.Plane
import Mathlib.Util.AssertNoSorry

/-! The original Plane → Density path supplies curvature as well as stationarity. -/

open LeanGeometry.Compat LeanGeometry.GMT.Varifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (P : OpenGA.Grassmannian E m) :
    IsIntegralOn Set.univ (planeVarifold P) ∧ IsStationaryOn Set.univ (planeVarifold P) :=
  ⟨isIntegralOn_planeVarifold P, isStationaryOn_planeVarifold P⟩

assert_no_sorry LeanGeometry.Compat.toPaperLib_curvature
assert_no_sorry LeanGeometry.Compat.toPaperLib_planeVarifold
assert_no_sorry LeanGeometry.Compat.hasDensityAt_of_stationary
