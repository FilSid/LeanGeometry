module

import LeanGeometry.Compat.Varifold.Plane
import Mathlib.Util.AssertNoSorry

/-! A nonzero integral stationary varifold with a prescribed area measure. -/

open LeanGeometry.Compat LeanGeometry.GMT.Varifold MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (P : OpenGA.Grassmannian E m) :
    ∃ V : Measure (E × OpenGA.Grassmannian E m), V ≠ 0 ∧
      weight V = μHE[m].restrict (P.plane : Set E) ∧
      IsIntegralOn univ V ∧ IsStationaryOn univ V :=
  ⟨planeVarifold P, planeVarifold_ne_zero P, weight_planeVarifold P,
    isIntegralOn_planeVarifold P, isStationaryOn_planeVarifold P⟩

assert_no_sorry LeanGeometry.Compat.toPaperLib_planeVarifold
assert_no_sorry LeanGeometry.Compat.planeVarifold_ne_zero
assert_no_sorry LeanGeometry.Compat.weight_planeVarifold
assert_no_sorry LeanGeometry.Compat.isIntegralOn_planeVarifold
assert_no_sorry LeanGeometry.Compat.isStationaryOn_planeVarifold

-- The original Plane → Density path still exports the curvature comparison.
assert_no_sorry LeanGeometry.Compat.toPaperLib_curvature
