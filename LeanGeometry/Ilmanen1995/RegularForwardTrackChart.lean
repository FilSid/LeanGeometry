module

public import LeanGeometry.Ilmanen1995.EdgeNormalCollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic

/-! # Smooth real charts along an actual compact forward track -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

private theorem regular_track_local_chart {W : Set Plane} (hW : IsOpen W)
    {P : Plane → ℂ} (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z)) (z : Plane) (hz : z ∈ W) :
    ∃ e : OpenPartialHomeomorph Plane ℂ, z ∈ e.source ∧ (e : Plane → ℂ) = P := by
  have hC := (hP z hz).contDiffAt (hW.mem_nhds hz)
  let L := fderiv ℝ P z
  have hL : Bijective L := hReg z hz
  let A : Plane ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
      (LinearMap.range_eq_top.mpr hL.2)
  have hA : (A : Plane →L[ℝ] ℂ) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hD : HasFDerivAt P (A : Plane →L[ℝ] ℂ) z := by
    rw [hA]
    exact (hC.differentiableAt (by decide)).hasFDerivAt
  exact ⟨hC.toOpenPartialHomeomorph P hD (by decide),
    hC.mem_toOpenPartialHomeomorph_source hD (by decide),ContDiffAt.toOpenPartialHomeomorph_coe ..⟩

/-- At a compact physical embedded phase arc of an actual regular forward
track, the same track is a smooth chart on an open strip across height zero.
The strip has a single positive uniform width and the chart's inverse is
literally the given physical track on its whole target. -/
public theorem exists_smooth_chart_of_regular_forward_track
    {K : Set ℝ} (hK : IsCompact K) {W : Set Plane} (hW : IsOpen W)
    (hKW : K ×ˢ ({0} : Set ℝ) ⊆ W)
    {P : Plane → ℂ} (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z))
    (hCore : InjOn (fun t : ℝ ↦ P (t,0)) K) :
    ∃ (e : OpenPartialHomeomorph ℂ Plane) (U : Set ℝ) (δ : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < δ ∧ e.target = U ×ˢ Ioo (-δ) δ ∧
      e.target ⊆ W ∧ (e.symm : Plane → ℂ) = P ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  have hZero (t : ℝ) (ht : t ∈ K) : (t,0) ∈ W := hKW ⟨ht,rfl⟩
  obtain ⟨U,δ,hU,hKU,hδ,hWide,hInj⟩ := exists_injOn_product_thickening hK hW hKW
    (fun t ht ↦ hP.continuousOn.continuousAt (hW.mem_nhds (hZero t ht))) hCore
    (fun t ht ↦ by
      obtain ⟨e,he,heq⟩ := regular_track_local_chart hW hP hReg (t,0) (hZero t ht)
      exact ⟨e.source,e.open_source.mem_nhds he,heq ▸ e.injOn⟩)
  let T : Set Plane := U ×ˢ Ioo (-δ) δ
  have hT : IsOpen T := hU.prod isOpen_Ioo
  have hTN : T ⊆ U ×ˢ Icc (-δ) δ := fun z hz ↦ ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
  have hTW : T ⊆ W := hTN.trans hWide
  let e₀ := (hInj.mono hTN).toPartialEquiv P T
  have hOpen (V : Set Plane) (hV : IsOpen V) (hVT : V ⊆ T) : IsOpen (P '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨E,hzE,hEq⟩ := regular_track_local_chart hW hP hReg z (hTW (hVT hz))
    have hLocal : IsOpen (P '' (V ∩ E.source)) := by
      rw [← hEq]
      exact (E.isOpen_image_iff_of_subset_source inter_subset_right).mpr
        (hV.inter E.open_source)
    exact Filter.mem_of_superset (hLocal.mem_nhds ⟨z,⟨hz,hzE⟩,rfl⟩)
      (image_mono inter_subset_left)
  have hOpen' : IsOpenMap (T.domRestrict P) := by
    intro V hV
    have hSub : Subtype.val '' V ⊆ T := by rintro _ ⟨u,_,rfl⟩; exact u.property
    change IsOpen ((fun x : T ↦ P x.val) '' V)
    rw [← image_image P (Subtype.val : T → Plane) V]
    exact hOpen _ (hT.isOpenMap_subtype_val V hV) hSub
  let E := OpenPartialHomeomorph.ofContinuousOpenRestrict e₀
    (hP.continuousOn.mono hTW) hOpen' hT
  have hE : (E : Plane → ℂ) = P := rfl
  have hES : E.source = T := rfl
  refine ⟨E.symm,U,δ,hU,hKU,hδ,hES,?_,hE,?_,?_⟩
  · change E.source ⊆ W
    rw [hES]
    exact hTW
  · intro y hy
    have hsource : E.symm y ∈ W := hTW (hES ▸ E.map_target hy)
    have hc := (hP (E.symm y) hsource).contDiffAt (hW.mem_nhds hsource)
    let L := fderiv ℝ P (E.symm y)
    have hL : Bijective L := hReg (E.symm y) hsource
    let A : Plane ≃L[ℝ] ℂ :=
      ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
        (LinearMap.range_eq_top.mpr hL.2)
    have hA : (A : Plane →L[ℝ] ℂ) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
    have hD : HasFDerivAt E (A : Plane →L[ℝ] ℂ) (E.symm y) := by
      rw [hA,hE]
      exact (hc.differentiableAt (by decide)).hasFDerivAt
    exact (E.contDiffAt_symm hy hD (hE ▸ hc)).contDiffWithinAt
  · rw [show (E.symm.symm : Plane → ℂ) = P from hE,E.symm_target,hES]
    exact hP.mono hTW


/-- The same real chart in signed depth, so positive inward displacement
appears at negative height. The horizontal parameter is exactly the original
forward parameter even across the physical zero section. -/
public theorem exists_signed_smooth_chart_of_regular_forward_track
    {K : Set ℝ} (hK : IsCompact K) {W : Set Plane} (hW : IsOpen W)
    (hKW : K ×ˢ ({0} : Set ℝ) ⊆ W)
    {P : Plane → ℂ} (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z))
    (hCore : InjOn (fun t : ℝ ↦ P (t,0)) K) :
    ∃ (e : OpenPartialHomeomorph ℂ Plane) (U : Set ℝ) (δ : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < δ ∧ e.target = U ×ˢ Ioo (-δ) δ ∧
      (e.symm : Plane → ℂ) = (fun z ↦ P (z.1,-z.2)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  let A : Plane ≃L[ℝ] Plane := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ)
  have hA (z : Plane) : A z = (z.1,-z.2) := rfl
  have hW' : IsOpen (A ⁻¹' W) := hW.preimage A.continuous
  have hKW' : K ×ˢ ({0} : Set ℝ) ⊆ A ⁻¹' W := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    obtain rfl : s = 0 := hs
    change A (t,0) ∈ W
    rw [hA,neg_zero]
    exact hKW ⟨ht,rfl⟩
  have hP' : ContDiffOn ℝ 2 (P ∘ A) (A ⁻¹' W) :=
    hP.comp A.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hReg' : ∀ z ∈ A ⁻¹' W, Bijective (fderiv ℝ (P ∘ A) z) := by
    intro z hz
    have hc := (hP (A z) hz).contDiffAt (hW.mem_nhds hz)
    have hd := (hc.differentiableAt (by decide)).hasFDerivAt
    rw [(hd.comp z A.toContinuousLinearMap.hasFDerivAt).fderiv]
    exact (hReg (A z) hz).comp A.bijective
  have hCore' : InjOn (fun t : ℝ ↦ (P ∘ A) (t,0)) K := by
    simpa only [Function.comp_apply,hA,neg_zero] using hCore
  obtain ⟨e,U,δ,hU,hKU,hδ,hT,_,hRead,hE,hInv⟩ :=
    exists_smooth_chart_of_regular_forward_track hK hW' hKW' hP' hReg' hCore'
  exact ⟨e,U,δ,hU,hKU,hδ,hT,hRead,hE,hInv⟩


/-- A compact embedded arc at any given forward height has a uniform local
smooth inverse around that height. This also applies to a single sample
point at either closed phase endpoint, without any global injectivity of
the physical zero section. -/
public theorem exists_smooth_chart_of_regular_forward_track_at_height
    {K : Set ℝ} (hK : IsCompact K) {W : Set Plane} (hW : IsOpen W)
    {s₀ : ℝ} (hKW : K ×ˢ ({s₀} : Set ℝ) ⊆ W)
    {P : Plane → ℂ} (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z))
    (hCore : InjOn (fun t : ℝ ↦ P (t,s₀)) K) :
    ∃ (e : OpenPartialHomeomorph ℂ Plane) (U : Set ℝ) (δ : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < δ ∧ e.target = U ×ˢ Ioo (-δ) δ ∧
      (e.symm : Plane → ℂ) = (fun z ↦ P (z.1,s₀+z.2)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  let A (z : Plane) := z+(0,s₀)
  have hA (z : Plane) : A z = (z.1,s₀+z.2) := by
    exact Prod.ext (add_zero _) (add_comm _ _)
  have hAC : ContDiff ℝ 2 A := contDiff_id.add contDiff_const
  have hW' : IsOpen (A ⁻¹' W) := hW.preimage hAC.continuous
  have hKW' : K ×ˢ ({0} : Set ℝ) ⊆ A ⁻¹' W := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    obtain rfl : s = 0 := hs
    change A (t,0) ∈ W
    rw [hA,add_zero]
    exact hKW ⟨ht,rfl⟩
  have hP' : ContDiffOn ℝ 2 (P ∘ A) (A ⁻¹' W) :=
    hP.comp hAC.contDiffOn (fun _ hz ↦ hz)
  have hReg' : ∀ z ∈ A ⁻¹' W, Bijective (fderiv ℝ (P ∘ A) z) := by
    intro z hz
    have hc := (hP (A z) hz).contDiffAt (hW.mem_nhds hz)
    have hd := (hc.differentiableAt (by decide)).hasFDerivAt
    have hDA : HasFDerivAt A (ContinuousLinearMap.id ℝ Plane) z :=
      (hasFDerivAt_id z).add_const _
    rw [(hd.comp z hDA).fderiv,ContinuousLinearMap.comp_id]
    exact hReg (A z) hz
  have hCore' : InjOn (fun t : ℝ ↦ (P ∘ A) (t,0)) K := by
    simpa only [Function.comp_apply,hA,add_zero] using hCore
  obtain ⟨e,U,δ,hU,hKU,hδ,hT,_,hRead,hE,hInv⟩ :=
    exists_smooth_chart_of_regular_forward_track hK hW' hKW' hP' hReg' hCore'
  exact ⟨e,U,δ,hU,hKU,hδ,hT,
    hRead.trans (funext (fun z ↦ congrArg P (hA z))),hE,hInv⟩

end LeanGeometry.Ilmanen1995
