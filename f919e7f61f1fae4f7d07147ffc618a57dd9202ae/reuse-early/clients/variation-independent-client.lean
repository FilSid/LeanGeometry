module
public import LeanGeometry.Compat.Varifold.FirstVariation.Basic
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Compat LeanGeometry.GMT.Varifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] {m : ℕ}

example : MeasurableEmbedding
    (fun p : E × OpenGA.Grassmannian E m ↦ (p.1, p.2.projection)) :=
  measurableEmbedding_position_projection

example (V : Measure (E × OpenGA.Grassmannian E m)) (X : E → E) :
    varifoldFirstVariation (toPaperLib V) X = firstVariation V X :=
  toPaperLib_firstVariation V X

example (V : Measure (E × OpenGA.Grassmannian E m)) (X : E → E) :
    varifoldFirstVariation (V.map fun p ↦ (p.1, p.2.projection)) X =
      ∫ p, LinearMap.trace ℝ E (p.2.projection.comp (fderiv ℝ X p.1)).toLinearMap ∂V :=
  toPaperLib_firstVariation V X

example [BorelSpace E] {V : Measure (E × OpenGA.Grassmannian E m)}
    {U : Set E} {X : E → E} (hV : IsOn U V) (hX : IsTestFieldOn U X) :
    Integrable (fun q : E × (E →L[ℝ] E) ↦ MeasureTheory.tangentialDivergence q.2 X q.1)
      (toPaperLib V) ∧ varifoldFirstVariation (toPaperLib V) X = firstVariation V X := by
  refine ⟨?_, toPaperLib_firstVariation V X⟩
  rw [toPaperLib, measurableEmbedding_position_projection.integrable_map_iff]
  exact hV.integrable_tangentialDivergence hX

#print sig LeanGeometry.Compat.measurableEmbedding_position_projection
assert_no_sorry LeanGeometry.Compat.measurableEmbedding_position_projection
#print axioms LeanGeometry.Compat.measurableEmbedding_position_projection
#print sig LeanGeometry.Compat.toPaperLib_firstVariation
assert_no_sorry LeanGeometry.Compat.toPaperLib_firstVariation
#print axioms LeanGeometry.Compat.toPaperLib_firstVariation

-- One atom on an arbitrary m-plane. The derivative is the identity.
example [BorelSpace E] (x : E) (P : OpenGA.Grassmannian E m) :
    varifoldFirstVariation (toPaperLib (Measure.dirac (x, P))) id = (m : ℝ) := by
  rw [toPaperLib_firstVariation, firstVariation, integral_dirac]
  simpa only [LeanGeometry.GMT.Varifold.tangentialDivergence, fderiv_id, ContinuousLinearMap.comp_id] using
    P.trace_projection
