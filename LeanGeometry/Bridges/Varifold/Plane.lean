module

public import LeanGeometry.Bridges.Varifold.Basic
public import LeanGeometry.GMT.Varifold.Plane

/-! # The projection representation of a linear plane -/

namespace LeanGeometry.Compat

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

public theorem toPaperLib_planeVarifold (P : OpenGA.Grassmannian E m) :
    toPaperLib (planeVarifold P) = flatPlaneVarifold m P.plane := by
  rw [toPaperLib, planeVarifold, Measure.map_map measurable_position_projection
    (show Measurable (fun x : E ↦ (x, P)) from measurable_id.prodMk measurable_const)]
  rfl

end LeanGeometry.Compat
