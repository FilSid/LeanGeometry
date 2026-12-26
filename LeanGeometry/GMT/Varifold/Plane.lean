module

public import LeanGeometry.GMT.Varifold.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # A linear plane of unit multiplicity -/

namespace LeanGeometry.Compat

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- Lift the area measure of a plane by its constant tangent field. -/
@[expose] public noncomputable def planeVarifold (P : OpenGA.Grassmannian E m) :
    Measure (E × OpenGA.Grassmannian E m) :=
  ((μHE[m] : Measure E).restrict (P.plane : Set E)).map fun x ↦ (x, P)

end LeanGeometry.Compat
