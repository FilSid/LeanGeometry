module

public import LeanGeometry.Ilmanen1995.StrongTangentOfLowDefect
public import LeanGeometry.Ilmanen1995.IntegralSurfaceVarifold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rectifiability from strong tangent planes

Two countable bases suffice. Fix an ambient neighborhood and an
approximate plane. Keep its centers for which the projection
inequality holds against every point in that neighborhood. This
gives Borel pieces without a measurable choice of tangent field.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem projection_distance_of_cone {K δ : ℝ} (hK : 1 < K)
    (hδ : K * (2*δ) = K-1) {x y : E} {P Q : SurfacePlane E}
    (hPQ : dist Q P < δ) (h : ‖(y-x) - P.val (y-x)‖ ≤ δ * ‖y-x‖) :
    dist y x ≤ K * dist (Q.val y) (Q.val x) := by
  have hdiff : ‖Q.val (y-x) - P.val (y-x)‖ ≤ δ * ‖y-x‖ := by
    rw [Subtype.dist_eq,dist_eq_norm] at hPQ
    exact ((Q.val-P.val).le_opNorm _).trans (mul_le_mul_of_nonneg_right hPQ.le (norm_nonneg _))
  have h1 := norm_le_norm_add_norm_sub (P.val (y-x)) (y-x)
  rw [norm_sub_rev (P.val (y-x))] at h1
  have h2 := norm_le_norm_add_norm_sub (Q.val (y-x)) (P.val (y-x))
  have h3 : ‖y-x‖ ≤ ‖Q.val (y-x)‖ + (2*δ) * ‖y-x‖ := by linarith
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  have h4 := mul_le_mul_of_nonneg_left h3 (zero_lt_one.trans hK).le
  rw [mul_add, ← mul_assoc K (2*δ), hδ] at h4
  linarith

set_option maxHeartbeats 800000 in
/-- Every prescribed distortion greater than one admits a countable
Borel cover by pieces on which projection has inverse Lipschitz constant
at most that distortion. No null subset of the carrier is discarded. -/
public theorem exists_countable_projection_patches_of_strong_tangent
    {A : Set E} (hm : MeasurableSet A)
    (ht : ∀ x ∈ A, ∃ P, HasStrongSurfaceTangent A x P)
    {K : ℝ} (hK : 1 < K) :
    ∃ (ι : Type) (_ : Countable ι) (B : ι → Set E) (L : ι → Submodule ℝ E),
      (⋃ i, B i) = A ∧ ∀ i, MeasurableSet (B i) ∧ Module.finrank ℝ (L i) = 2 ∧
        ∀ x ∈ B i, ∀ y ∈ B i,
          dist x y ≤ K * dist ((L i).orthogonalProjectionOnto x)
            ((L i).orthogonalProjectionOnto y) := by
  classical
  let δ := (K-1) / (2*K)
  have hk : 0 < K := zero_lt_one.trans hK
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  have hd' : K * (2*δ) = K-1 := by unfold δ; field_simp
  let J := (TopologicalSpace.countableBasis E) ×
    (TopologicalSpace.countableBasis (SurfacePlane E))
  let U (i : J) : Set E := i.1.val
  let V (i : J) : Set (SurfacePlane E) := i.2.val
  have hnb (i : J) : (V i).Nonempty := TopologicalSpace.nonempty_of_mem_countableBasis i.2.property
  choose Q hQ using hnb
  choose L hL hP using fun i ↦ (Q i).property
  let D (i : J) := A ∩ U i
  let B (i : J) := D i ∩ ⋂ y ∈ D i, {x | dist y x ≤ K * dist ((Q i).val y) ((Q i).val x)}
  let ι := Shrink.{0} J
  let e : ι ≃ J := (equivShrink.{0} J).symm
  refine ⟨ι,Countable.of_equiv _ e.symm, B ∘ e,L ∘ e,?_,?_⟩
  · apply Subset.antisymm (iUnion_subset (fun _ ↦ inter_subset_left.trans inter_subset_left))
    intro x hx
    obtain ⟨P,hxP⟩ := ht x hx
    obtain ⟨s,hs,hxs,hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis E).mem_nhds_iff.mp (hxP δ hd)
    obtain ⟨t,ht',_,htsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis _).mem_nhds_iff.mp (Metric.ball_mem_nhds P hd)
    let i : J := (⟨s,hs⟩,⟨t,ht'⟩)
    refine mem_iUnion.mpr ⟨e.symm i,?_⟩
    rw [e.apply_symm_apply]
    refine ⟨⟨hx,hxs⟩,mem_iInter₂.mpr fun y hy ↦ ?_⟩
    exact projection_distance_of_cone hK hd' (Metric.mem_ball.mp (htsub (hQ i)))
      (hsub hy.2 hy.1)
  · intro j
    let i := e j
    refine ⟨?_,hL i,?_⟩
    · have hU : IsOpen (U i) := TopologicalSpace.isOpen_of_mem_countableBasis i.1.property
      exact (hm.inter hU.measurableSet).inter (isClosed_biInter (fun y _ ↦
        isClosed_le (continuous_const.dist continuous_id)
          (continuous_const.mul (continuous_const.dist (Q i).val.continuous)))).measurableSet
    · intro x hx y hy
      have h : dist x y ≤ K * dist ((Q i).val x) ((Q i).val y) := mem_iInter₂.mp hy.2 x hx.1
      change dist x y ≤ K * dist ((L i).orthogonalProjectionOnto x) ((L i).orthogonalProjectionOnto y)
      rw [Subtype.dist_eq, (L i).coe_orthogonalProjectionOnto_apply,
        (L i).coe_orthogonalProjectionOnto_apply, hP i]
      exact h

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem inverse_projection_patch {B : Set E} {L : Submodule ℝ E} {K : ℝ≥0}
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (L.orthogonalProjectionOnto x)
      (L.orthogonalProjectionOnto y)) :
    InjOn L.orthogonalProjectionOnto B ∧
    LipschitzOnWith K (invFunOn L.orthogonalProjectionOnto B)
      (L.orthogonalProjectionOnto '' B) := by
  have hi : InjOn L.orthogonalProjectionOnto B := by
    intro x hx y hy he
    apply dist_le_zero.mp
    simpa [he] using h x hx y hy
  refine ⟨hi,LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hy]
  exact h x hx y hy

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem plane_lipschitz_image_of_projection_patch
    {B : Set E} {L : Submodule ℝ E} (hL : Module.finrank ℝ L = 2)
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 2 * dist (L.orthogonalProjectionOnto x)
      (L.orthogonalProjectionOnto y)) :
    ∃ (D : Set Plane) (f : Plane → E) (K : ℝ≥0), LipschitzOnWith K f D ∧ f '' D = B := by
  let e : Plane ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,hL])
  let D := L.orthogonalProjectionOnto '' B
  obtain ⟨hi,hLip⟩ := inverse_projection_patch (K := 2) (L := L) (B := B) (by simpa)
  refine ⟨e ⁻¹' D, (invFunOn L.orthogonalProjectionOnto B) ∘ e,
    2 * ‖e.toContinuousLinearMap‖₊,
    hLip.comp e.toContinuousLinearMap.lipschitzWith.lipschitzOnWith (mapsTo_preimage _ _),?_⟩
  rw [image_comp, image_preimage_eq _ e.surjective]
  exact hi.leftInvOn_invFunOn.image_image

/-- A Borel set admitting strong tangent two-planes is countably
two-rectifiable in the same sense used for proper immersed images. -/
public theorem isCountablySurfaceRectifiable_of_strong_tangent
    {A : Set E} (hm : MeasurableSet A)
    (ht : ∀ x ∈ A, ∃ P, HasStrongSurfaceTangent A x P) :
    IsCountablySurfaceRectifiable A := by
  obtain ⟨ι,hι,B,L,hA,hB⟩ :=
    exists_countable_projection_patches_of_strong_tangent hm ht (by norm_num : (1:ℝ) < 2)
  choose D f K hLip hEq using fun i ↦
    plane_lipschitz_image_of_projection_patch (hB i).2.1 (hB i).2.2
  refine ⟨ι,hι,D,f,K,hLip,?_⟩
  simp only [hEq,hA,sdiff_self,measure_empty]

end LeanGeometry.Ilmanen1995
