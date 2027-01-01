module

public import LeanGeometry.Ilmanen1995.PlaneGraphHessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! # The normal height in an arbitrary ambient dimension

Both the input coordinates and the output projection used to recover the
height are contractions. The parameter Hessian bound therefore applies
to the actual height over the tangent subspace with the same constant.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function Set Metric
open scoped InnerProductSpace ContDiff Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : Fin 2 → E} {F : P → E} {z : P} {t C : ℝ}

private theorem projected_height_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (π : X →L[ℝ] P) (N : E →L[ℝ] E) (hπ : ∀ a, ‖π a‖ ≤ ‖a‖) (hN : ∀ x, ‖N x‖ ≤ ‖x‖)
    (ht : 0 < t) (hg : ContDiffOn ℝ ∞ F (ball z t)) (hz : ∀ v, N (D F z v) = 0)
    (hC : 0 ≤ C) (hH : ∀ y ∈ ball z t, ‖D (D F) y‖ ≤ C) :
    let H := fun a : X ↦ N (F (z + π a) - F z)
    D H 0 = 0 ∧ ∀ a ∈ ball (0 : X) t, ContDiffAt ℝ ∞ H a ∧ ‖D (D H) a‖ ≤ C := by
  let H := fun a : X ↦ N (F (z + π a) - F z)
  let f := fun a : X ↦ z + π a
  have hf (a) (ha : a ∈ ball (0:X) t) : f a ∈ ball z t := by
    simpa [f, dist_eq_norm, mem_ball] using (hπ a).trans_lt (mem_ball_zero_iff.mp ha)
  have hdiff (a) (ha : a ∈ ball (0:X) t) := hg.contDiffAt (isOpen_ball.mem_nhds (hf a ha))
  have hd (a) (ha : a ∈ ball (0:X) t) (v : X) : D H a v = N (D F (f a) (π v)) := by
    have h := N.hasFDerivAt.comp a ((((hdiff a ha).differentiableAt (by simp)).hasFDerivAt.comp a
      (π.hasFDerivAt.const_add z)).sub_const (F z))
    exact DFunLike.congr_fun h.fderiv v
  constructor
  · change D H 0 = 0
    ext v
    rw [hd _ (mem_ball_self ht)]
    simp [f, hz]
  intro a ha
  constructor
  · exact N.contDiff.contDiffAt.comp a (((hdiff a ha).comp a
      (contDiffAt_const.add π.contDiff.contDiffAt)).sub contDiffAt_const)
  change ‖D (D H) a‖ ≤ C
  apply norm_fderiv_le_of_lip' ℝ hC
  filter_upwards [isOpen_ball.mem_nhds ha] with b hb
  have hm := (convex_ball z t).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ ((hg.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right
      (m := 1) (by simp)).differentiableAt_one) hH (hf a ha) (hf b hb)
  have hba : ‖f b - f a‖ ≤ ‖b-a‖ := by simpa [f, map_sub] using hπ (b-a)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply, hd b hb, hd a ha, ← map_sub, ← sub_apply]
  exact (hN _).trans (((D F (f b) - D F (f a)).le_opNorm (π v)).trans (mul_le_mul
    (hm.trans (mul_le_mul_of_nonneg_left hba hC)) (hπ v) (norm_nonneg _) (by positivity)))

/-- The normal graph and the original parametrization have the same
intersection with the prescribed ambient ball. -/
public theorem exists_normal_height_of_plane_patch {S : Set E} {q : E}
    (ht : 0 < t) (he : Orthonormal ℝ e)
    (hg : ContDiffOn ℝ ∞ F (ball (planeCoords e q) t))
    (hp : F (planeCoords e q) = q) (hz : D F (planeCoords e q) = planeLift e)
    (hπ : ∀ y ∈ ball (planeCoords e q) t, planeCoords e (F y) = y)
    (hC : 0 ≤ C) (hH : ∀ y ∈ ball (planeCoords e q) t, ‖D (D F) y‖ ≤ C)
    (hi : F '' ball (planeCoords e q) t ⊆ S)
    (hc : S ∩ ball q t ⊆ F '' ball (planeCoords e q) t) :
    ∃ (L : Submodule ℝ E) (H : L → E),
      Module.finrank ℝ L = 2 ∧ H 0 = 0 ∧ D H 0 = 0 ∧
      (∀ a ∈ ball (0:L) t, ContDiffAt ℝ ∞ H a ∧ ContinuousLinearMap.opNorm (D (D H) a) ≤ C) ∧
      (∀ a : L, H a ∈ Lᗮ) ∧
      (fun a : L ↦ q + (a : E) + H a) '' ball (0:L) t ⊆ S ∧
      S ∩ ball q t ⊆ (fun a : L ↦ q + (a : E) + H a) '' ball (0:L) t := by
  let L := LinearMap.range (planeLift e).toLinearMap
  let π := (planeCoords e).comp L.subtypeL
  let z := planeCoords e q
  let H := fun a : L ↦ Lᗮ.starProjection (F (z + π a) - F z)
  have hproj (x : E) : L.starProjection x = planeLift e (planeCoords e x) := by
    apply L.eq_starProjection_of_mem_orthogonal (show planeLift e (planeCoords e x) ∈ L from
      ⟨planeCoords e x, rfl⟩)
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    exact inner_planeLift_eq_zero (by rw [map_sub, planeCoords_planeLift he, sub_self]) u
  have hrank : Module.finrank ℝ L = 2 := by
    have hinj : Injective (planeLift e).toLinearMap :=
      LeftInverse.injective (planeCoords_planeLift he)
    rw [show L = _ from rfl, LinearMap.finrank_range_of_inj hinj]
    simp
  have hπ' (a : L) : ‖π a‖ ≤ ‖a‖ := norm_planeCoords_le he a.val
  have hzero (v : P) : Lᗮ.starProjection (D F z v) = 0 := by
    rw [show D F z = _ from hz, L.starProjection_orthogonal_val, hproj, planeCoords_planeLift he,
      sub_self]
  have hm (a : L) (ha : a ∈ ball (0:L) t) : z + π a ∈ ball z t := by
    simpa [dist_eq_norm, mem_ball] using (hπ' a).trans_lt (mem_ball_zero_iff.mp ha)
  have heq (a : L) (ha : a ∈ ball (0:L) t) : q + (a : E) + H a = F (z + π a) := by
    have ha' : planeLift e (π a) = a.val :=
      (hproj _).symm.trans (Submodule.starProjection_eq_self_iff.mpr a.property)
    unfold H
    rw [L.starProjection_orthogonal_val, hproj, map_sub, hπ _ (hm a ha), show F z = q from hp]
    rw [show planeCoords e q = z from rfl, add_sub_cancel_left, ha']
    abel
  obtain ⟨hd, hh⟩ := projected_height_bounds π Lᗮ.starProjection hπ'
    Lᗮ.norm_starProjection_apply_le ht hg hzero hC hH
  refine ⟨L, H, hrank, by simp [H], hd, hh, fun _ ↦ Lᗮ.starProjection_apply_mem _, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [heq a ha]
    exact hi (mem_image_of_mem _ (hm a ha))
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hc hx
    have hcoord : planeCoords e x = y := hyx ▸ hπ y hy
    let a := L.orthogonalProjectionOnto (x - q)
    have ha : a ∈ ball (0:L) t := by
      apply mem_ball_zero_iff.mpr
      exact (L.norm_starProjection_apply_le (x-q)).trans_lt (by rw [← dist_eq_norm]; exact hx.2)
    have hπa : z + π a = y := by
      change planeCoords e q + planeCoords e (L.starProjection (x - q)) = y
      rw [hproj, planeCoords_planeLift he, map_sub, add_sub_cancel, hcoord]
    exact ⟨a, ha, (heq a ha).trans ((congrArg F hπa).trans hyx)⟩

end LeanGeometry.Ilmanen1995
