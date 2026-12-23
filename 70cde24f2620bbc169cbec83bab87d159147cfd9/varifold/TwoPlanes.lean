module
import LeanGeometry.Compat.Varifold.FirstVariation

open LeanGeometry.Compat MeasureTheory Module Submodule
open scoped InnerProductSpace

-- The same atom with perpendicular choices of plane has the same position marginal.
-- A single nonzero field can be normal to one of the joint measures and tangent to the other.
example :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (v : E) (V W : Measure (E × OpenGA.Grassmannian E 1)),
      v ≠ 0 ∧ varifoldWeight 1 (toPaperLib V) = varifoldWeight 1 (toPaperLib W) ∧
      (∀ᵐ q ∂toPaperLib V, q.2 v = 0) ∧ ¬ (∀ᵐ q ∂toPaperLib W, q.2 v = 0) := by
  intro E
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let P : OpenGA.Grassmannian E 1 := ⟨ℝ ∙ v, finrank_span_singleton hv⟩
  have hdim : finrank ℝ (ℝ ∙ v)ᗮ = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin]
  let Q : OpenGA.Grassmannian E 1 := ⟨(ℝ ∙ v)ᗮ, hdim⟩
  refine ⟨v, Measure.dirac (0, Q), Measure.dirac (0, P), hv, ?_, ?_, ?_⟩
  · rw [toPaperLib_weight, toPaperLib_weight]
    simp [LeanGeometry.GMT.Varifold.weight]
  · rw [toPaperLib, measurableEmbedding_position_projection.ae_map_iff, ae_dirac_eq]
    exact Submodule.starProjection_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) v
  · rw [toPaperLib, measurableEmbedding_position_projection.ae_map_iff, ae_dirac_eq]
    change ¬ P.projection v = 0
    rwa [(P.projection_eq_self_iff v).mpr (Submodule.mem_span_singleton_self v)]
