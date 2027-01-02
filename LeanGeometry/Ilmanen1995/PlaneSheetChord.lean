module

public import LeanGeometry.Ilmanen1995.SheetChord
public import LeanGeometry.Ilmanen1995.UnitGraphEstimates

/-! # Tangent approximation from an arbitrary-codimension normal graph

The inverse chart uses projection onto the actual two-plane. Its norm
comparison is made before passing to real product coordinates.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set
open scoped ContDiff InnerProductSpace

local notation "Plane" => ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} {x : E} {L : Submodule ℝ E} {H : L → E} {r s δ : ℝ}

/-- The half-ball lies over a convex subset of the graph domain, so
the slope bound controls every chord from its center. -/
public theorem HasGraphEstimateOnBall.hasSheetChord
    (h : HasGraphEstimateOnBall Z x L H r s δ) (hr : 0 < r) (hs : 0 < s) (hδ : δ ≤ 1/2) :
    HasSheetChord Z x (s/2) := by
  obtain ⟨hdim,h0,hd,Ω,ho,hB,_,himage,hC,hN,hbound⟩ := h
  let e : Plane ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,hdim])
  let p := e.symm.toContinuousLinearMap.comp L.orthogonalProjectionOnto
  let R : Plane → L := fun t ↦ e (t - p x)
  let F : Plane → E := fun t ↦ x + (R t : E) + H (R t)
  have hx : R (p x) = 0 := by simp [R]
  have hzero : (0 : L) ∈ Ω := hB (mem_ball_self (half_pos hs))
  have hR : HasFDerivAt R e.toContinuousLinearMap (p x) := by
    have he := e.hasFDerivAt.comp (p x) ((hasFDerivAt_id (𝕜 := ℝ) (p x)).sub_const (p x))
    exact he
  have hR' : ContDiff ℝ 1 R := e.contDiff.comp (contDiff_id.sub contDiff_const)
  have hh : ContDiffAt ℝ 1 H (R (p x)) :=
    (hC.contDiffAt (ho.mem_nhds (hx.symm ▸ hzero))).of_le (by simp)
  have hF : ContDiffAt ℝ 1 F (p x) :=
    (contDiffAt_const.add (L.subtypeL.contDiff.comp hR').contDiffAt).add
      (hh.comp _ hR'.contDiffAt)
  have hf : fderiv ℝ F (p x) = L.subtypeL.comp e.toContinuousLinearMap := by
    have ht := (((L.subtypeL.hasFDerivAt.comp (p x) hR).const_add x).add
      (hh.differentiableAt_one.hasFDerivAt.comp (p x) hR)).fderiv
    rw [hx,hd,ContinuousLinearMap.zero_comp,add_zero] at ht
    exact ht
  refine ⟨p,F,hF,fun y hy ↦ ?_⟩
  have hy' : y ∈ Z ∩ ball x s := ⟨hy.1, ball_subset_ball (half_le_self hs.le) hy.2⟩
  rw [← himage] at hy'
  obtain ⟨a,ha,he⟩ := hy'
  have hyx : y - x = (a : E) + H a := by rw [← he]; dsimp only; abel
  have hproj : L.orthogonalProjectionOnto (y - x) = a := by
    rw [hyx,map_add,L.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hN a ha),add_zero]
  have hpa : e (p (y-x)) = a := by
    change e (e.symm (L.orthogonalProjectionOnto (y-x))) = a
    rw [e.apply_symm_apply,hproj]
  have hRa : R (p y) = a := by unfold R; rw [← map_sub,hpa]
  have hle : ‖a‖ ≤ ‖y-x‖ := hproj ▸ L.norm_orthogonalProjectionOnto_apply_le _
  have ha' : a ∈ ball (0:L) (s/2) := by
    rw [mem_ball,dist_zero_right]
    exact hle.trans_lt (by simpa [mem_ball,dist_eq_norm] using hy.2)
  have hb (z) (hz : z ∈ ball (0:L) (s/2)) : ‖fderiv ℝ H z‖ ≤ 1/2 := by
    have hb := hbound 0 hzero z (hB hz) 0 hzero 0 hzero
    refine le_trans ?_ (hb.trans hδ)
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hr.le
      (ContinuousLinearMap.opNorm_nonneg _)))
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _)))
    exact le_add_of_nonneg_left (div_nonneg (norm_nonneg _) hr.le)
  have hlem := (convex_ball (0:L) (s/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hC.contDiffAt (ho.mem_nhds (hB hz))).differentiableAt (by simp))
    hb (mem_ball_self (half_pos hs)) ha'
  rw [h0,sub_zero,sub_zero] at hlem
  refine ⟨by unfold F; rw [hRa]; exact he, ?_⟩
  rw [hf]
  change ‖(y-x) - (e (p (y-x)) : E)‖ ≤ _
  rw [hpa,hyx,add_sub_cancel_left,← hyx]
  exact hlem.trans (mul_le_mul_of_nonneg_left hle (by norm_num))

end LeanGeometry.Ilmanen1995
