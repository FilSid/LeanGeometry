module

public import LeanGeometry.Ilmanen1995.PhaseCorrectedChordPanel
public import LeanGeometry.Ilmanen1995.SmoothChordBands
import all LeanGeometry.Ilmanen1995.SmoothChordBands
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual variable-depth material panel of a closed subchord -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Set Function Filter Topology
open scoped ContDiff

local notation "J" => Icc (0 : ℝ) 1
local notation "Square" => J ×ˢ J
local notation "Plane" => ℝ × ℝ

private theorem positive_chordBandCoordinate_fderiv_injective
    {q d : ℝ → ℝ} {z : Plane}
    (hq : DifferentiableAt ℝ q z.1) (hd : DifferentiableAt ℝ d z.1)
    (hqD : 0 < deriv q z.1) (hd0 : 0 < d z.1) :
    Injective (fderiv ℝ (chordBandCoordinate q d) z) := by
  let N : Plane ≃L[ℝ] Plane := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ)
  let S := chordBandCoordinate q (fun t ↦ -d t)
  have hHeight : DifferentiableAt ℝ (fun w : Plane ↦ 1-w.2) z := by fun_prop
  have hS : DifferentiableAt ℝ S z := by
    unfold S chordBandCoordinate
    exact (hq.comp z differentiableAt_fst).prodMk (hHeight.mul (hd.neg.comp z differentiableAt_fst))
  have he : chordBandCoordinate q d = N ∘ S := by
    funext t
    change (q t.1,(1-t.2)*d t.1) = (q t.1,-((1-t.2)*(-d t.1)))
    exact Prod.ext rfl (by ring)
  have hI : Injective (fderiv ℝ S z) :=
    fderiv_chordBandCoordinate_injective hq hd.neg hqD (neg_lt_zero.mpr hd0)
  have hN : fderiv ℝ (N : Plane → Plane) (S z) = (N : Plane →L[ℝ] Plane) :=
    N.toContinuousLinearMap.fderiv
  rw [he,fderiv_comp z N.differentiableAt hS,hN]
  exact N.injective.comp hI

/-- A real subinterval of the actual chord parameter has a closed,
nondegenerate coordinate panel. The chord parameter is affine along the
lower side and the stored longitudinal phase is affine along the upper
side. The two normals use the actual endpoint depths, which may differ. -/
public theorem exists_native_subchordPanel_coordinates
    {q D : ℝ → ℝ}
    (hQ : ∀ t ∈ J, ContDiffAt ℝ 2 q t) (hD : ∀ t ∈ J, ContDiffAt ℝ 2 D t)
    (hDeriv : ∀ t ∈ J, 0 < deriv q t) (hDpos : ∀ t ∈ J, 0 < D t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    ∃ (K : Plane → Plane) (U : Set Plane),
      IsOpen U ∧ Square ⊆ U ∧ ContDiffOn ℝ 2 K U ∧
      IsClosedEmbedding (fun z : ↥Square ↦ K z.val) ∧
      (∀ z ∈ Square, Injective (fderiv ℝ K z)) ∧
      K '' Square = {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ∧
      (∀ t : ℝ, K (t,0) = (q (lineMap a b t),D (lineMap a b t))) ∧
      (∀ t ∈ J, K (t,1) = (lineMap (q a) (q b) t,0)) ∧
      ∀ u : ℝ, K (0,u) = (q a,(1-u)*D a) ∧ K (1,u) = (q b,(1-u)*D b) := by
  classical
  let f : ℝ →ᵃ[ℝ] ℝ := lineMap a b
  let q' := q ∘ f
  let d' := D ∘ f
  have hF : f '' J = Icc a b := by
    rw [← segment_eq_image_lineMap,segment_eq_Icc hab.le]
  have hFMap : MapsTo f J (Icc a b) := fun _ ht ↦ hF ▸ mem_image_of_mem _ ht
  have hFJ : MapsTo f J J := fun t ht ↦ Icc_subset_Icc ha.1 hb.2 (hFMap ht)
  have hFC : ContDiff ℝ 2 f := contDiff_lineMap _ _
  have hq'C (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 2 q' t :=
    (hQ _ (hFJ ht)).comp t hFC.contDiffAt
  have hd'C (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 2 d' t :=
    (hD _ (hFJ ht)).comp t hFC.contDiffAt
  have hq'D (t : ℝ) (ht : t ∈ J) : 0 < deriv q' t := by
    have h := ((hQ _ (hFJ ht)).differentiableAt (by norm_num)).hasDerivAt.comp t
      (hasDerivAt_lineMap (a := a) (b := b))
    change HasDerivAt q' (deriv q (f t)*(b-a)) t at h
    rw [h.deriv]
    exact mul_pos (hDeriv _ (hFJ ht)) (sub_pos.mpr hab)
  have hd'p (t : ℝ) (ht : t ∈ J) : 0 < d' t := hDpos _ (hFJ ht)
  have hq0 : q' 0 = q a := by simp [q',f]
  have hq1 : q' 1 = q b := by simp [q',f]
  have hd0 : d' 0 = D a := by simp [d',f]
  have hd1 : d' 1 = D b := by simp [d',f]
  have hMono : StrictMonoOn q' J :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht ↦ (hq'C t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hq'D t (interior_subset ht))
  have hJ0 : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have hJ1 : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hlen : 0 < q b-q a := sub_pos.mpr (by
    simpa only [hq0,hq1] using hMono hJ0 hJ1 zero_lt_one)
  let normPhase (t : ℝ) := (q' t-q a)/(q b-q a)
  have hPhaseC (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 2 normPhase t :=
    ((hq'C t ht).sub contDiffAt_const).div_const _
  have hPhaseD (t : ℝ) (ht : t ∈ J) : 0 < deriv normPhase t := by
    have h := (((hq'C t ht).differentiableAt (by norm_num)).hasDerivAt.sub_const (q a)).div_const
      (q b-q a)
    change HasDerivAt normPhase _ t at h
    rw [h.deriv]
    exact div_pos (hq'D t ht) hlen
  have hPhase0 : normPhase 0 = 0 := by simp [normPhase,hq0]
  have hPhase1 : normPhase 1 = 1 := by simp [normPhase,hq1,hlen.ne']
  obtain ⟨V,k,hV,hJV,hKC,hKMap,hKMono,hK0,hK1,hKD,hRead,_⟩ :=
    exists_regular_closedPhaseInverse_of_contDiffAt hPhaseC hPhaseD hPhase0 hPhase1
  let A := longitudinalPhaseBlend k
  obtain ⟨hAE,hAR,hA0,hA1,hSides⟩ :=
    longitudinalPhaseBlend_closedSquare (hKC.continuousOn.mono hJV) hKMono hK0 hK1
  obtain ⟨hAC,hAD⟩ := longitudinalPhaseBlend_C2 hV hJV hKC hKD
  have hAImg : A '' Square = Square :=
    (range_domRestrict (s := Square) (f := A)).symm.trans hAR
  have hAMap : MapsTo A Square Square := fun _ ht ↦ hAImg ▸ mem_image_of_mem A ht
  let B := chordBandCoordinate q' d'
  have hBV (z : Plane) (hz : z ∈ Square) : (B z).2 ∈ Icc 0 (d' z.1) := by
    change (1-z.2)*d' z.1 ∈ Icc 0 (d' z.1)
    exact ⟨mul_nonneg (sub_nonneg.mpr hz.2.2) (hd'p _ hz.1).le,
      mul_le_of_le_one_left (hd'p _ hz.1).le (sub_le_self _ hz.2.1)⟩
  have hBInj : InjOn B Square := by
    intro z hz w hw he
    have h₁ : q' z.1 = q' w.1 := congrArg Prod.fst he
    have hzw := hMono.injOn hz.1 hw.1 h₁
    have h₂ : (1-z.2)*d' z.1 = (1-w.2)*d' w.1 := congrArg Prod.snd he
    rw [← hzw] at h₂
    exact Prod.ext hzw (by linarith [mul_right_cancel₀ (hd'p _ hz.1).ne' h₂])
  have hBS (z : Plane) (hz : z ∈ Square) : ContDiffAt ℝ 2 B z := by
    unfold B chordBandCoordinate
    exact ((hq'C z.1 hz.1).comp z contDiffAt_fst).prodMk
      ((contDiffAt_const.sub contDiffAt_snd).mul ((hd'C z.1 hz.1).comp z contDiffAt_fst))
  let T : Set Plane := {z | ContDiffAt ℝ 2 B z}
  have hT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (show ContDiffAt ℝ 2 B z from hz).eventually (by norm_num)
  have hTC : ContDiffOn ℝ 2 B T := fun z hz ↦ (show ContDiffAt ℝ 2 B z from hz).contDiffWithinAt
  have hBD (z : Plane) (hz : z ∈ Square) : Injective (fderiv ℝ B z) :=
    positive_chordBandCoordinate_fderiv_injective
      ((hq'C _ hz.1).differentiableAt (by norm_num)) ((hd'C _ hz.1).differentiableAt (by norm_num))
      (hq'D _ hz.1) (hd'p _ hz.1)
  let K := B ∘ A
  let U := (V ×ˢ (univ : Set ℝ)) ∩ A ⁻¹' T
  have hU : IsOpen U := hAC.continuousOn.isOpen_inter_preimage (hV.prod isOpen_univ) hT
  have hSU : Square ⊆ U := fun z hz ↦ ⟨⟨hJV hz.1,mem_univ _⟩,hBS _ (hAMap hz)⟩
  have hC : ContDiffOn ℝ 2 K U := hTC.comp (hAC.mono inter_subset_left) inter_subset_right
  have hI : InjOn K Square := hBInj.comp
    (fun _ hx _ hy he ↦ congrArg Subtype.val (hAE.injective (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hy⟩) he))
    hAMap
  let _ : CompactSpace ↥Square := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hKE : IsClosedEmbedding (fun z : ↥Square ↦ K z.val) :=
    (hC.continuousOn.mono hSU).domRestrict.isClosedEmbedding
      (fun x y he ↦ Subtype.ext (hI x.property y.property he))
  refine ⟨K,U,hU,hSU,hC,hKE,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hzV : z ∈ V ×ˢ (univ : Set ℝ) := (hSU hz).1
    have haD := ((hAC z hzV).contDiffAt ((hV.prod isOpen_univ).mem_nhds hzV)
      ).differentiableAt (by norm_num)
    have hbD := (hBS _ (hAMap hz)).differentiableAt (by norm_num)
    change Injective (fderiv ℝ (B ∘ A) z)
    rw [fderiv_comp z hbD haD]
    exact (hBD _ (hAMap hz)).comp (hAD z hz)
  · change (B ∘ A) '' Square = _
    rw [Set.image_comp,hAImg]
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨f z.1,hFMap hz.1,rfl,hBV z hz⟩
    · rintro ⟨t,ht,he,hd⟩
      obtain ⟨s,hs,rfl⟩ := hF.symm ▸ ht
      have hds := hd'p s hs
      change w.2 ∈ Icc 0 (d' s) at hd
      have hFrac₀ : 0 ≤ w.2/d' s := div_nonneg hd.1 hds.le
      have hFrac₁ : w.2/d' s ≤ 1 := (div_le_one hds).mpr hd.2
      refine ⟨(s,1-w.2/d' s),⟨hs,⟨sub_nonneg.mpr hFrac₁,sub_le_self _ hFrac₀⟩⟩,?_⟩
      apply Prod.ext
      · exact he.symm
      · change (1-(1-w.2/d' s))*d' s = w.2
        rw [sub_sub_cancel,div_mul_cancel₀ _ hds.ne']
  · intro t
    change B (longitudinalPhaseBlend k (t,0)) = _
    rw [hA0]
    simp [B,chordBandCoordinate,q',d',f]
  · intro t ht
    change B (longitudinalPhaseBlend k (t,1)) = _
    rw [hA1]
    apply Prod.ext
    · have h := hRead t ht
      change (q' (k t)-q a)/(q b-q a) = t at h
      rw [div_eq_iff hlen.ne'] at h
      change q' (k t) = lineMap (q a) (q b) t
      rw [lineMap_apply_ring']
      linarith
    · simp [B,chordBandCoordinate]
  · intro t
    change B (longitudinalPhaseBlend k (0,t)) = _ ∧ B (longitudinalPhaseBlend k (1,t)) = _
    rw [(hSides t).1,(hSides t).2]
    simp [B,chordBandCoordinate,hq0,hq1,hd0,hd1]

/-- A chosen subchord of the actual positive polygon bounds a smooth
material panel. The coordinate panel retains the exact native region,
the lower edge uses the affine restricted chord, and the upper edge
uses the affine original phase endpoints. -/
public theorem exists_native_subchord_forwardPanel_of_region
    {P : Plane → ℂ} {W : Set Plane} (hW : IsOpen W) (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Injective (fderiv ℝ P z))
    {q D : ℝ → ℝ} (hQ : ∀ t ∈ J, ContDiffAt ℝ 2 q t) (hD : ∀ t ∈ J, ContDiffAt ℝ 2 D t)
    (hDeriv : ∀ t ∈ J, 0 < deriv q t)
    {u v : ℂ} (hChord : ∀ t ∈ J, P (q t,D t) = lineMap u v t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hDpos : ∀ t ∈ J, 0 < D t)
    (hRegion : {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ⊆ W)
    (hInj : InjOn P {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)}) :
    ∃ (K : Plane → Plane) (U : Set Plane), let H := P ∘ K
      IsOpen U ∧ Square ⊆ U ∧ ContDiffOn ℝ 2 H U ∧
      IsClosedEmbedding (fun z : ↥Square ↦ H z.val) ∧
      (∀ z ∈ Square, Injective (fderiv ℝ H z)) ∧
      K '' Square = {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ∧
      (∀ t ∈ J, H (t,0) = lineMap (lineMap u v a) (lineMap u v b) t ∧
        H (t,1) = P (lineMap (q a) (q b) t,0)) ∧
      ∀ s : ℝ, H (0,s) = P (q a,(1-s)*D a) ∧ H (1,s) = P (q b,(1-s)*D b) := by
  obtain ⟨K,U,hU,hSU,hKC,hKE,hKD,hImg,hLower,hUpper,hSides⟩ :=
    exists_native_subchordPanel_coordinates hQ hD hDeriv hDpos ha hb hab
  have hSub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hGraph : MapsTo K Square {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} :=
    fun _ hz ↦ hImg ▸ mem_image_of_mem K hz
  let O := U ∩ K ⁻¹' W
  have hO : IsOpen O := hKC.continuousOn.isOpen_inter_preimage hU hW
  have hSO : Square ⊆ O := fun z hz ↦ ⟨hSU hz,hRegion (hGraph hz)⟩
  let H := P ∘ K
  have hHC : ContDiffOn ℝ 2 H O := hP.comp (hKC.mono inter_subset_left) inter_subset_right
  let _ : CompactSpace ↥Square := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hHE : IsClosedEmbedding (fun z : ↥Square ↦ H z.val) :=
    (hHC.continuousOn.mono hSO).domRestrict.isClosedEmbedding
      (fun x y he ↦ hKE.injective (hInj (hGraph x.property) (hGraph y.property) he))
  refine ⟨K,O,hO,hSO,hHC,hHE,?_,hImg,?_,?_⟩
  · intro z hz
    have h1 := ((hKC z (hSU hz)).contDiffAt (hU.mem_nhds (hSU hz))).differentiableAt (by norm_num)
    have ht := hRegion (hGraph hz)
    have h2 := ((hP (K z) ht).contDiffAt (hW.mem_nhds ht)).differentiableAt (by norm_num)
    change Injective (fderiv ℝ (P ∘ K) z)
    rw [fderiv_comp z h2 h1]
    exact (hReg _ ht).comp (hKD z hz)
  · intro t ht
    refine ⟨?_,congrArg P (hUpper t ht)⟩
    change P (K (t,0)) = _
    rw [hLower,hChord _ (hSub (by
      rw [← segment_eq_Icc hab.le]
      exact lineMap_mem_segment ℝ _ _ ht))]
    exact (lineMap u v).apply_lineMap a b t
  · intro t
    exact ⟨congrArg P (hSides t).1,congrArg P (hSides t).2⟩


/-- Use a closed forward rectangle that contains the actual variable-depth
region. Its depth bound only controls the open differential domain. -/
public theorem exists_native_subchord_forwardPanel
    {P : Plane → ℂ} {W : Set Plane} (hW : IsOpen W) (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Injective (fderiv ℝ P z))
    {q D : ℝ → ℝ} (hQ : ∀ t ∈ J, ContDiffAt ℝ 2 q t) (hD : ∀ t ∈ J, ContDiffAt ℝ 2 D t)
    (hDeriv : ∀ t ∈ J, 0 < deriv q t)
    {u v : ℂ} (hChord : ∀ t ∈ J, P (q t,D t) = lineMap u v t)
    {a b R : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hHeight : ∀ t ∈ J, D t ∈ Ioc 0 R)
    (hBox : Icc (q a) (q b) ×ˢ Icc 0 R ⊆ W)
    (hInj : InjOn P {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)}) :
    ∃ (K : Plane → Plane) (U : Set Plane), let H := P ∘ K
      IsOpen U ∧ Square ⊆ U ∧ ContDiffOn ℝ 2 H U ∧
      IsClosedEmbedding (fun z : ↥Square ↦ H z.val) ∧
      (∀ z ∈ Square, Injective (fderiv ℝ H z)) ∧
      K '' Square = {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ∧
      (∀ t ∈ J, H (t,0) = lineMap (lineMap u v a) (lineMap u v b) t ∧
        H (t,1) = P (lineMap (q a) (q b) t,0)) ∧
      ∀ s : ℝ, H (0,s) = P (q a,(1-s)*D a) ∧ H (1,s) = P (q b,(1-s)*D b) := by
  have hSub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hMono : StrictMonoOn q J :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht ↦ (hQ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hDeriv t (interior_subset ht))
  apply exists_native_subchord_forwardPanel_of_region hW hP hReg hQ hD hDeriv hChord ha hb hab
    (fun t ht ↦ (hHeight t ht).1) ?_ hInj
  rintro w ⟨t,ht,he,hd⟩
  exact hBox ⟨⟨he.symm ▸ hMono.monotoneOn ha (hSub ht) ht.1,
      he.symm ▸ hMono.monotoneOn (hSub ht) hb ht.2⟩,hd.1,hd.2.trans (hHeight _ (hSub ht)).2⟩

end LeanGeometry.Ilmanen1995
