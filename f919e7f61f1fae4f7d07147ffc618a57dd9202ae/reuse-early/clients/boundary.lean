module

import LeanGeometry.Compat.Varifold.FirstVariation
import LeanGeometry.Compat.Rectifiable.Surface

open LeanGeometry LeanGeometry.Compat LeanGeometry.GMT.Varifold MeasureTheory

-- The cover comparison does not use scalar multiplication on its target.
example (A : Set ℤ) : Ilmanen1995.IsCountablySurfaceRectifiable A ↔
    TauCeti.CountablyRectifiable 2 A :=
  isCountablySurfaceRectifiable_iff A

-- Retain the original specialization for real finite dimensional spaces.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (A : Set F) :
    Ilmanen1995.IsCountablySurfaceRectifiable A ↔ TauCeti.CountablyRectifiable 2 A :=
  isCountablySurfaceRectifiable_iff A

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {m : ℕ} {U : Set E}
    {V : Measure (E × OpenGA.Grassmannian E m)} {H : E → E}

-- Transport of a spatial restriction needs only measurability of the set.
example (hU : MeasurableSet U) :
    toPaperLib (V.restrict (Prod.fst ⁻¹' U)) =
      (toPaperLib V).restrict (Prod.fst ⁻¹' U) ∧
    varifoldWeight m (toPaperLib (V.restrict (Prod.fst ⁻¹' U))) = (weight V).restrict U := by
  refine ⟨(Measure.restrict_map (μ := V) measurableEmbedding_position_projection.measurable
    (measurable_fst hU)).symm, ?_⟩
  rw [toPaperLib_weight]
  exact (Measure.restrict_map (μ := V) measurable_fst hU).symm

-- Orthogonal curvature needs its own hypothesis even though the test integral agrees.
example [OpensMeasurableSpace E] (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H)
    (X : E → E) :
    MeasureTheory.HasOrthogonalMeanCurvatureOn m U (toPaperLib V) H ∧
      varifoldFirstVariation (toPaperLib V) X = firstVariation V X :=
  ⟨toPaperLib_curvature h, toPaperLib_firstVariation V X⟩

example [BorelSpace E] (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H) :
    MeasureTheory.HasOrthogonalMeanCurvatureOn m U (toPaperLib V) H :=
  toPaperLib_curvature h
