module

public import LeanGeometry.Compat.Varifold.Basic
public import LeanGeometry.GMT.Varifold.FirstVariation
public import PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow

/-! # First variation under the change from planes to projection operators

The position-projection map is a measurable embedding. The normality
condition therefore transfers even for a field presented only almost everywhere.
-/

namespace LeanGeometry.Compat

open MeasureTheory GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

omit [BorelSpace E] in
/-- The embedded projection model preserves null sets in both directions. -/
public theorem measurableEmbedding_position_projection :
    MeasurableEmbedding (fun p : E × OpenGA.Grassmannian E m ↦ (p.1, p.2.projection)) :=
  MeasurableEmbedding.id.prodMap
    OpenGA.Grassmannian.isometry_projection.isClosedEmbedding.measurableEmbedding

omit [BorelSpace E] in
/-- First variation agrees on the two representations of each plane. -/
public theorem toPaperLib_firstVariation (V : Measure (E × OpenGA.Grassmannian E m)) (X : E → E) :
    varifoldFirstVariation (toPaperLib V) X = firstVariation V X := by
  rw [varifoldFirstVariation_def, toPaperLib, measurableEmbedding_position_projection.integral_map]
  rfl

/-- For the boundaryless identity, normality and first variation transfer together. -/
public theorem toPaperLib_curvature {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
    {H : E → E} (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H) :
    MeasureTheory.HasOrthogonalMeanCurvatureOn m U (toPaperLib V) H := by
  rw [MeasureTheory.hasOrthogonalMeanCurvatureOn_iff, hasGeneralizedMeanCurvatureOn_def,
    toPaperLib_weight]
  refine ⟨⟨toPaperLib_varifold h.1.1, ?_⟩, ?_⟩
  · intro X hX
    rw [toPaperLib_firstVariation]
    exact h.1.2.2 hX
  · exact measurableEmbedding_position_projection.ae_map_iff.mpr h.2

end LeanGeometry.Compat
