module

public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-! # A proper injective material restriction is smoothly embedded -/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Function Manifold Set TopologicalSpace Topology
open scoped ContDiff

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

/-- Closedness is asserted in the relative target, while smooth embedding
is asserted in the ambient space. -/
public theorem isSmoothEmbedding_of_proper_injOn (U : Opens A.manifold) {B : Set E}
    (g : U → B) (hg : ∀ x, (g x : E) = A.immersion x.val) (hp : IsProperMap g)
    (hi : InjOn A.immersion U) :
    IsClosedEmbedding g ∧ IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : U ↦ A.immersion x.val) := by
  have hinj : Injective g := by
    intro x y he
    exact Subtype.ext (hi x.2 y.2 ((hg x).symm.trans
      ((congrArg Subtype.val he).trans (hg y))))
  have hcl : IsClosedEmbedding g :=
    .of_continuous_injective_isClosedMap hp.continuous hinj hp.isClosedMap
  have he : IsSmoothEmbedding IP IP ∞ (Subtype.val : U → A.manifold) := .of_opens U
  refine ⟨hcl, ?_, ?_⟩
  · refine (A.contMDiff_immersion.comp he.contMDiff).isImmersion_of_injective_mfderiv
      (by simp) fun x ↦ ?_
    rw [mfderiv_comp x (A.contMDiff_immersion.mdifferentiable (by simp) _)
      (he.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.coe_comp]
    exact (A.injective_mfderiv_immersion _).comp (he.isImmersion.mfderiv_injective (by simp) x)
  · rw [show (fun x : U ↦ A.immersion x.val) = Subtype.val ∘ g from (funext hg).symm]
    exact IsEmbedding.subtypeVal.comp hcl.isEmbedding

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
