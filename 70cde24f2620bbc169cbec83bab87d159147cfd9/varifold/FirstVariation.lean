module
import LeanGeometry.Compat.Varifold.FirstVariation
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Compat MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
  {H X : E → E}

-- Normality concerns the joint measure, even for an arbitrary unmeasurable H.
example : (∀ᵐ q ∂toPaperLib V, q.2 (H q.1) = 0) ↔
    (∀ᵐ p ∂V, p.2.plane.starProjection (H p.1) = 0) :=
  measurableEmbedding_position_projection.ae_map_iff

-- The revised implication must apply to any position sigma algebra containing the opens.
example [OpensMeasurableSpace E] (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H) :
    MeasureTheory.HasOrthogonalMeanCurvatureOn m U (toPaperLib V) H ∧
    (∀ ⦃Y : E → E⦄, IsC1CompactlySupportedOn U Y →
      Integrable (fun y ↦ ⟪H y, Y y⟫_ℝ) (varifoldWeight m (toPaperLib V)) ∧
      varifoldFirstVariation (toPaperLib V) Y =
        -(∫ y, ⟪H y, Y y⟫_ℝ ∂varifoldWeight m (toPaperLib V))) ∧
    (∀ᵐ q ∂toPaperLib V, q.2 (H q.1) = 0) := by
  have hc := toPaperLib_curvature h
  obtain ⟨hgen, hn⟩ := MeasureTheory.hasOrthogonalMeanCurvatureOn_iff.mp hc
  exact ⟨hc, hgen.2, hn⟩

variable [BorelSpace E]

-- All tests share the original H. Both variations and the curvature pairing are genuine integrals.
example (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H)
    (hX : ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ U) :
    IsVarifoldOn m U (toPaperLib V) ∧
    Integrable (GMT.Varifold.tangentialDivergence X) V ∧
    Integrable (fun q ↦ LinearMap.trace ℝ E
      (q.2.comp (fderiv ℝ X q.1)).toLinearMap) (toPaperLib V) ∧
    Integrable (fun y ↦ ⟪H y, X y⟫_ℝ) (varifoldWeight m (toPaperLib V)) ∧
    (∫ q, LinearMap.trace ℝ E (q.2.comp (fderiv ℝ X q.1)).toLinearMap ∂toPaperLib V) =
      -(∫ y, ⟪H y, X y⟫_ℝ ∂varifoldWeight m (toPaperLib V)) ∧
    (∀ᵐ q ∂toPaperLib V, q.2 (H q.1) = 0) := by
  have result : MeasureTheory.HasOrthogonalMeanCurvatureOn m U (toPaperLib V) H :=
    toPaperLib_curvature h
  rw [MeasureTheory.hasOrthogonalMeanCurvatureOn_iff] at result
  exact ⟨result.1.1, h.1.1.integrable_tangentialDivergence hX,
    result.1.1.integrable_tangentialDivergence hX, (result.1.2 hX).1, (result.1.2 hX).2,
    result.2⟩

-- A nonzero tangent vector at an atom does not become normal under transport.
example (x : E) (P : OpenGA.Grassmannian E m) (htan : H x ∈ P.plane) (hn : H x ≠ 0) :
    ¬ (∀ᵐ q ∂toPaperLib (Measure.dirac (x, P)), q.2 (H q.1) = 0) := by
  rw [toPaperLib, measurableEmbedding_position_projection.ae_map_iff, ae_dirac_eq]
  change ¬ P.projection (H x) = 0
  rwa [(P.projection_eq_self_iff _).mpr htan]

-- At zero curvature this branch agrees with the stationary convention.
example (h : GMT.Varifold.IsStationaryOn U V) :
    IsStationaryVarifoldOn m U (toPaperLib V) :=
  MeasureTheory.hasOrthogonalMeanCurvatureOn_zero_iff.mp
    (toPaperLib_curvature (GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff.mpr h))

assert_no_sorry LeanGeometry.Compat.toPaperLib_curvature
#print axioms LeanGeometry.Compat.toPaperLib_curvature
