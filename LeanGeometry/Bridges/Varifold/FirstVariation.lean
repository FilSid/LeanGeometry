module

public import LeanGeometry.Bridges.Varifold.FirstVariation.Basic
public import PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow

/-! # Transferring orthogonal mean curvature to PaperLib

The measurable embedding also transfers the almost-everywhere normality condition.
-/

namespace LeanGeometry.Compat

open MeasureTheory GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {m : ℕ}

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
