module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Kuratowski

/-! # De Lellis–Spadaro, Lemma 4.10

The Kuratowski embedding takes values in a Banach space that need not be
separable. Restrict its codomain to the closed real span of the image.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace Set lp

/-- Every separable metric space embeds isometrically into a separable
real Banach space. This includes the complete domains of Lemma 4.10. -/
theorem dls_separable_banach_embedding (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B),
      CompleteSpace B ∧ SeparableSpace B ∧ ∃ i : X → B, Isometry i := by
  let F := kuratowskiEmbedding X
  have hF : Isometry F := kuratowskiEmbedding.isometry X
  let V := Submodule.span ℝ (range F)
  let W := V.topologicalClosure
  have hsep := ((isSeparable_range hF.continuous).span (R := ℝ)).closure
  have hc := V.isClosed_topologicalClosure
  have hmem (x : X) : F x ∈ W := V.le_topologicalClosure
    (Submodule.subset_span (mem_range_self x))
  refine ⟨W, inferInstance, inferInstance, hc.completeSpace_coe, hsep.separableSpace,
    fun x => ⟨F x,hmem x⟩, ?_⟩
  exact fun x y => hF x y

end LeanGeometry.QValued
