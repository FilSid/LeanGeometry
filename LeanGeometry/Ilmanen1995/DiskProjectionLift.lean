module

public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialLog
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # Inward lifts in almost horizontal disks -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Topology TauCeti
open scoped ContDiff Manifold InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem inner_lift_pos {P T : Submodule ℝ E} {X W : E}
    (hT : W ∈ T) (hW : P.starProjection W = P.starProjection X)
    (ht : 0 < ‖T.starProjection X‖)
    (ha : ‖T.starProjection - P.starProjection‖ ≤ 1 / 100)
    (hb : ‖T.starProjection - P.starProjection‖ * ‖X‖ ≤ ‖T.starProjection X‖ / 100) :
    0 < ⟪X,W⟫_ℝ := by
  let u := T.starProjection X
  let L := T.starProjection - P.starProjection
  have hw := Submodule.starProjection_eq_self_iff.mpr hT
  have he : L (X - W) = u - W := by
    change T.starProjection (X - W) - P.starProjection (X - W) = _
    rw [map_sub, map_sub, hW, hw, sub_self, sub_zero]
  have hle : ‖u - W‖ ≤ ‖u‖ / 100 + 1 / 100 * ‖W‖ := by
    rw [← he]
    refine (L.le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_sub_le X W) (norm_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add hb (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have ht' : 0 < ‖u‖ := ht
  have hw' : ‖W‖ ≤ ‖u - W‖ + ‖u‖ := by
    rw [norm_sub_rev]
    exact le_trans (le_of_eq (congrArg norm (sub_add_cancel W u).symm)) (norm_add_le _ _)
  have hlt : ‖u - W‖ < ‖u‖ := by linarith
  have h := (real_inner_le_norm u (u - W)).trans_lt (mul_lt_mul_of_pos_left hlt ht')
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← sq] at h
  have he' : ⟪u,W⟫_ℝ = ⟪X,W⟫_ℝ := by
    change ⟪T.starProjection X,W⟫_ℝ = _
    rw [T.inner_starProjection_left_eq_right, hw]
  rw [← he']
  linarith

namespace EmbeddedShrinkerChartAtlas

variable (A : EmbeddedShrinkerChartAtlas E) (q : E) (P : Submodule ℝ E)

/-- At a radial minimum the projected radius vanishes. -/
public theorem projection_zero_at_min {V : Set A.manifold} {z : A.manifold}
    (hz : z ∈ V) (ho : IsOpen V) (hmin : ∀ x ∈ V, x ≠ z → ‖A.immersion z - q‖ < ‖A.immersion x - q‖)
    (hP : Pᗮ = normalSubspace IP A.immersion z) :
    P.orthogonalProjectionOnto (A.immersion z) = P.orthogonalProjectionOnto q := by
  have hm : IsLocalMin (atlasRadialSq A q) z := by
    filter_upwards [ho.mem_nhds hz] with w hw
    by_cases h : w = z
    · rw [h]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hmin w hw h).le 2) two_pos.le
  have h0 : mfderiv IP IR (atlasRadialSq A q) z = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.mp (hm.mem_criticalPoints (I := IP))
  let f := fun y : E ↦ ‖y - q‖ ^ 2 / 2
  have hd : HasFDerivAt f (innerSL ℝ (A.immersion z - q)) (A.immersion z) := by
    have hh := (((hasFDerivAt_id (𝕜 := ℝ) (A.immersion z)).sub_const q).norm_sq).mul_const
      (1 / 2 : ℝ)
    rw [show (fun w : E ↦ ‖id w - q‖ ^ 2 * (1 / 2 : ℝ)) = f from
      funext fun w ↦ by dsimp [f]; ring] at hh
    convert hh using 1
    ext v
    simp [two_smul]
    ring
  have he := mfderiv_comp (f := A.immersion) (g := f) z hd.differentiableAt.mdifferentiableAt
    (A.contMDiff_immersion.mdifferentiableAt (by simp))
  change mfderiv IP IR (f ∘ A.immersion) z = 0 at h0
  rw [h0, mfderiv_eq_fderiv, hd.fderiv] at he
  have hn : A.immersion z - q ∈ Pᗮ := by
    rw [hP]
    exact TauCeti.mem_normalSubspace_iff.mpr fun v ↦ (DFunLike.congr_fun he v).symm
  rw [← sub_eq_zero, ← map_sub]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hn

/-- A sufficiently small projection tilt gives a local diffeomorphism. -/
public theorem projection_local (x : A.manifold)
    (hdim : Module.finrank ℝ Plane = Module.finrank ℝ P)
    (ha : ‖(normalSubspace IP A.immersion x)ᗮ.starProjection - P.starProjection‖ ≤ 1 / 100) :
    IsLocalDiffeomorphAt IP 𝓘(ℝ, P) ∞
      (P.orthogonalProjectionOnto ∘ A.immersion) x := by
  have hf := A.contMDiff_immersion
  have hg := P.orthogonalProjectionOnto.contDiff.contMDiff.comp hf
  refine isLocalDiffeomorphAt_of_injective_mfderiv hg.contMDiffOn isOpen_univ
    (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) ?_ hdim
  rw [mfderiv_comp x (P.orthogonalProjectionOnto.differentiableAt.mdifferentiableAt)
    (hf.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, P.orthogonalProjectionOnto.fderiv]
  intro v w hv
  let L : TangentSpace IP x →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) A.immersion x
  let T := L.range
  have ht : (normalSubspace IP A.immersion x)ᗮ = T := Submodule.orthogonal_orthogonal T
  rw [congrArg (fun S : Submodule ℝ E ↦ S.starProjection) ht] at ha
  have hT : L (v - w) ∈ T := ⟨v - w,rfl⟩
  have hP : P.starProjection (L (v - w)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    change P.orthogonalProjectionOnto (L v) = P.orthogonalProjectionOnto (L w) at hv
    exact congrArg Subtype.val hv
  have hb := (T.starProjection - P.starProjection).le_opNorm (L (v - w))
  rw [sub_apply, Submodule.starProjection_eq_self_iff.mpr hT, hP, sub_zero] at hb
  have hz : ‖L (v - w)‖ = 0 := by
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (L (v - w))), norm_nonneg (L (v - w))]
  apply A.injective_mfderiv_immersion x
  exact sub_eq_zero.mp ((map_sub L v w).symm.trans (norm_eq_zero.mp hz))

/-- The inward segment in the projected tangent plane has a local lift
with strictly decreasing distance from the ambient centre. -/
public theorem inward_projection_lift (x : A.manifold)
    (hl : IsLocalDiffeomorphAt IP 𝓘(ℝ, P) ∞ (P.orthogonalProjectionOnto ∘ A.immersion) x)
    (ht : 0 < ‖(normalSubspace IP A.immersion x)ᗮ.starProjection (A.immersion x - q)‖)
    (ha : ‖(normalSubspace IP A.immersion x)ᗮ.starProjection - P.starProjection‖ ≤ 1 / 100)
    (hb : ‖(normalSubspace IP A.immersion x)ᗮ.starProjection - P.starProjection‖ *
      ‖A.immersion x - q‖ ≤ ‖(normalSubspace IP A.immersion x)ᗮ.starProjection
        (A.immersion x - q)‖ / 100) (W : Set A.manifold) (hw : W ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ W,
      P.orthogonalProjectionOnto (A.immersion y) = P.orthogonalProjectionOnto (A.immersion x) -
        t • (P.orthogonalProjectionOnto (A.immersion x) - P.orthogonalProjectionOnto q) ∧
      ‖A.immersion y - q‖ < ‖A.immersion x - q‖ := by
  let g := P.orthogonalProjectionOnto ∘ A.immersion
  let ψ (t : ℝ) := g x - t • (g x - P.orthogonalProjectionOnto q)
  have hψ : HasDerivAt ψ (-(g x - P.orthogonalProjectionOnto q)) 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (g x - P.orthogonalProjectionOnto q)).const_sub (g x))
  have hψ0 : ψ 0 = g x := by simp [ψ]
  let γ := hl.localInverse ∘ ψ
  have hγ : MDifferentiableAt IR IP γ 0 :=
    (show MDifferentiableAt 𝓘(ℝ, P) IP hl.localInverse (ψ 0) by
      rw [hψ0]; exact hl.contMDiffAt_localInverse.mdifferentiableAt (by simp)).comp 0
        hψ.differentiableAt.mdifferentiableAt
  have h0 : γ 0 = x := by
    unfold γ; rw [comp_apply, hψ0]; exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hproj : g ∘ γ =ᶠ[𝓝 0] ψ := by
    filter_upwards [hψ.continuousAt.eventually (show ∀ᶠ u in 𝓝 (ψ 0), u ∈ hl.localInverse.source
      by rw [hψ0]; exact hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)]
      with t ht using hl.localInverse_right_inv ht
  let f := A.immersion ∘ γ
  have hi := A.contMDiff_immersion.mdifferentiableAt (x := γ 0) (by simp)
  have hf : DifferentiableAt ℝ f 0 := mdifferentiableAt_iff_differentiableAt.mp (hi.comp 0 hγ)
  let v := deriv f 0
  have hv : v ∈ (normalSubspace IP A.immersion x)ᗮ := by
    have h := mfderiv_comp 0 hi hγ
    rw [mfderiv_eq_fderiv] at h
    rw [← h0]
    let D : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) A.immersion (γ 0)
    change v ∈ D.rangeᗮᗮ
    rw [Submodule.orthogonal_orthogonal]
    exact ⟨mfderiv IR IP γ 0 (1 : ℝ), (DFunLike.congr_fun h (1 : ℝ)).symm⟩
  have hD : P.orthogonalProjectionOnto v = -(g x - P.orthogonalProjectionOnto q) :=
    (P.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).unique
      (hψ.congr_of_eventuallyEq hproj)
  have he : P.starProjection (-v) = P.starProjection (A.immersion x - q) := by
    have hh : P.orthogonalProjectionOnto (-v) =
        P.orthogonalProjectionOnto (A.immersion x - q) := by
      rw [map_neg, hD, neg_neg, map_sub]; rfl
    exact congrArg Subtype.val hh
  have hpos := inner_lift_pos ((normalSubspace IP A.immersion x)ᗮ.neg_mem hv) he ht ha hb
  rw [inner_neg_right] at hpos
  have hs := (hf.hasDerivAt.sub_const q).norm_sq
  have hneg : 2 * ⟪f 0 - q, deriv f 0⟫_ℝ < 0 := by
    change 2 * ⟪A.immersion (γ 0) - q, v⟫_ℝ < 0
    rw [h0]; linarith
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hs).2
  have hm : ∀ᶠ t in 𝓝 0, γ t ∈ W :=
    hγ.continuousAt.eventually (show ∀ᶠ y in 𝓝 (γ 0), y ∈ W by rwa [h0])
  filter_upwards [hlim.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin,
    hm.filter_mono nhdsWithin_le_nhds, hproj.filter_mono nhdsWithin_le_nhds] with t h ht hwt heq
  refine ⟨γ t, hwt, heq, ?_⟩
  change slope (fun t ↦ ‖f t - q‖ ^ 2) 0 t < 0 at h
  rw [slope_def_field, sub_zero, div_lt_iff₀ (show 0 < t from ht), zero_mul, sub_neg] at h
  change ‖A.immersion (γ t) - q‖ ^ 2 < ‖A.immersion (γ 0) - q‖ ^ 2 at h
  rw [h0] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end EmbeddedShrinkerChartAtlas
end LeanGeometry.Ilmanen1995
