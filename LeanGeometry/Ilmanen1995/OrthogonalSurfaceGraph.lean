module

public import LeanGeometry.Ilmanen1995.IntegralPlaneEvolution
import Mathlib.Tactic.Positivity

/-! # Orthogonal surface graphs and the differential of the projection -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The part of the ambient set in an open window is exactly an
orthogonal graph over an open set in a two-plane. The graph map takes
values in the ambient space, so the height is `F a - a`. -/
@[expose] public def IsOrthogonalSurfaceGraph (A U : Set E) (L : Submodule ℝ E)
    (Ω : Set L) (F : L → E) : Prop :=
  Module.finrank ℝ L = 2 ∧ IsOpen U ∧ IsOpen Ω ∧ F '' Ω = A ∩ U ∧
    ∀ a ∈ Ω, L.orthogonalProjectionOnto (F a) = a

variable {A U : Set E} {L : Submodule ℝ E} {Ω : Set L} {F : L → E}

/-- The two projection identities, including their differential.
The last identity ensures genuine rank two at every parameter. -/
public theorem IsOrthogonalSurfaceGraph.projection
    (hG : IsOrthogonalSurfaceGraph A U L Ω F) (hf : ContDiffOn ℝ 1 F Ω) :
    (∀ x ∈ A ∩ U, L.orthogonalProjectionOnto x ∈ Ω ∧ F (L.orthogonalProjectionOnto x) = x) ∧
    ∀ a ∈ Ω, F a ∈ A ∩ U ∧ F a - (a : E) ∈ Lᗮ ∧
      (L.orthogonalProjectionOnto.comp (fderiv ℝ F a) = ContinuousLinearMap.id ℝ L) ∧
      Injective (fderiv ℝ F a) := by
  obtain ⟨_,_,ho,he,hp⟩ := hG
  constructor
  · rw [← he]
    rintro _ ⟨a,ha,rfl⟩
    rw [hp a ha]
    exact ⟨ha,rfl⟩
  intro a ha
  have hd := (hf.contDiffAt (ho.mem_nhds ha)).differentiableAt_one.hasFDerivAt
  have hde : HasFDerivAt (L.orthogonalProjectionOnto ∘ F) (ContinuousLinearMap.id ℝ L) a := by
    apply (hasFDerivAt_id a).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ha] with b hb
    exact hp b hb
  have hc := (L.orthogonalProjectionOnto.hasFDerivAt.comp a hd).unique hde
  refine ⟨he ▸ mem_image_of_mem F ha,?_,hc,?_⟩
  · rw [← L.orthogonalProjectionOnto_eq_zero_iff,map_sub,hp a ha,
      L.orthogonalProjectionOnto_mem_subspace_eq_self,sub_self]
  exact (show LeftInverse L.orthogonalProjectionOnto (fderiv ℝ F a) from
    fun b ↦ DFunLike.congr_fun hc b).injective

end LeanGeometry.Ilmanen1995
