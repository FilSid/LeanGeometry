module

public import LeanGeometry.Bridges.Varifold.Basic
public import LeanGeometry.GMT.Varifold.FirstVariation

/-! # First variation under the change from planes to projection operators

The position-projection map is a measurable embedding, so first variation
can be compared without choosing a mean curvature field.
-/

namespace LeanGeometry.Compat

open MeasureTheory GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ}

/-- The embedded projection model preserves null sets in both directions. -/
public theorem measurableEmbedding_position_projection :
    MeasurableEmbedding (fun p : E × OpenGA.Grassmannian E m ↦ (p.1, p.2.projection)) :=
  MeasurableEmbedding.id.prodMap
    OpenGA.Grassmannian.isometry_projection.isClosedEmbedding.measurableEmbedding

/-- First variation agrees on the two representations of each plane. -/
public theorem toPaperLib_firstVariation (V : Measure (E × OpenGA.Grassmannian E m)) (X : E → E) :
    varifoldFirstVariation (toPaperLib V) X = firstVariation V X := by
  rw [varifoldFirstVariation_def, toPaperLib, measurableEmbedding_position_projection.integral_map]
  rfl

end LeanGeometry.Compat
