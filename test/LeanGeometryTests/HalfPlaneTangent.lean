module

import LeanGeometry.GMT.Rectifiable.HalfPlane
import Mathlib.Util.AssertNoSorry

/-! At a half-plane edge every cone captures the set, yet unit blow-up fails. -/

open LeanGeometry.GMT MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P Q : OpenGA.Grassmannian E 2} {v : E}

example (hv : v ∈ P.plane) (hne : v ≠ 0) :
    HasDensityAt 2 ((μHE[2] : Measure E).restrict (halfPlane P v)) 0 (1 / 2) ∧
    (∀ ε : ℝ, 0 < ε → {y ∈ halfPlane P v | ε * ‖y‖ < ‖y - P.projection y‖} = ∅) ∧
    ¬ HasUnitTangentAt (halfPlane P v) 0 Q :=
  ⟨hasDensityAt_halfPlane hv hne, fun _ hε ↦ halfPlane_outsideCone_eq_empty P v hε,
    not_hasFlatTangentAt_halfPlane hv hne⟩

assert_no_sorry LeanGeometry.GMT.isClosed_halfPlane
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt.plane_subset
assert_no_sorry LeanGeometry.GMT.hasDensityAt_halfPlane
assert_no_sorry LeanGeometry.GMT.halfPlane_outsideCone_eq_empty
assert_no_sorry LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane
#print axioms LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane
#print axioms LeanGeometry.GMT.hasDensityAt_halfPlane

assert_no_sorry LeanGeometry.GMT.HasDensityAt
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt
assert_no_sorry LeanGeometry.GMT.halfPlane
