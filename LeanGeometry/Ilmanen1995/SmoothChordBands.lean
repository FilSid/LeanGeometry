module

public import LeanGeometry.Ilmanen1995.InscribedChordTransversality
public import LeanGeometry.Ilmanen1995.RadialWedgeTriangles
import all LeanGeometry.Ilmanen1995.RadialWedgeTriangles -- for the verified square subdivision
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import all LeanGeometry.Ilmanen1995.RadialWedgeOrientation -- for the fixed half-turn differential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Smooth triangular charts of a chord-to-collar band -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => I ×ˢ I
local notation "Δ" => standardCoordinateTriangle

/-- At chord parameter `t`, interpolate on the material normal fiber
from the chord height to zero. -/
@[expose] public def chordBandCoordinate (h k : ℝ → ℝ) (z : Plane) : Plane :=
  (h z.1,(1-z.2)*k z.1)

/-- Relative interpolation with its original affine parametrization
along the inner chord. -/
@[expose] public noncomputable def materialChordBand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q : E) (z : Plane) : E :=
  let C := e ∘ lineMap p q
  e.symm (chordBandCoordinate (Prod.fst ∘ C) (Prod.snd ∘ C) z)

/-- The actual zero-section-to-chord region in one collar chart. -/
@[expose] public noncomputable def materialChordBandRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q : E) : Set E :=
  {y ∈ e.source | ∃ t ∈ I, (e y).1 = (e (lineMap p q t)).1 ∧
    (e y).2 ∈ Icc (e (lineMap p q t)).2 0}

private theorem chordBand_height_mem {k : ℝ} (hk : k ≤ 0) {s : ℝ} (hs : s ∈ I) :
    (1-s)*k ∈ Icc k 0 := by
  refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hk⟩
  simpa only [one_mul] using mul_le_mul_of_nonpos_right (show 1-s ≤ 1 by linarith [hs.1]) hk

private theorem fderiv_chordBandCoordinate_injective {h k : ℝ → ℝ} {z : Plane}
    (hh : DifferentiableAt ℝ h z.1) (hk : DifferentiableAt ℝ k z.1)
    (h' : 0 < deriv h z.1) (hn : k z.1 < 0) :
    Injective (fderiv ℝ (chordBandCoordinate h k) z) := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hhF : HasFDerivAt (fun u : Plane ↦ h u.1) (deriv h z.1 • L) z := by
    have hL : deriv h z.1 • L = (ContinuousLinearMap.toSpanSingleton ℝ (deriv h z.1)).comp L := by
      apply ContinuousLinearMap.ext
      intro u
      simp [mul_comm]
    rw [hL]
    exact hh.hasDerivAt.hasFDerivAt.comp z L.hasFDerivAt
  have hkF : HasFDerivAt (fun u : Plane ↦ k u.1) (deriv k z.1 • L) z := by
    have hL : deriv k z.1 • L = (ContinuousLinearMap.toSpanSingleton ℝ (deriv k z.1)).comp L := by
      apply ContinuousLinearMap.ext
      intro u
      simp [mul_comm]
    rw [hL]
    exact hk.hasDerivAt.hasFDerivAt.comp z L.hasFDerivAt
  have hsF : HasFDerivAt (fun u : Plane ↦ 1-u.2) (-M) z :=
    M.hasFDerivAt.const_sub 1
  have hFD := hhF.prodMk (hsF.mul hkF)
  have hEq : fderiv ℝ (chordBandCoordinate h k) z = _ := hFD.fderiv
  rw [hEq]
  intro u v he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change deriv h z.1*u.1 = deriv h z.1*v.1 at h₁
  have hU := mul_left_cancel₀ h'.ne' h₁
  change (1-z.2)*(deriv k z.1*u.1) + k z.1*(-u.2) =
    (1-z.2)*(deriv k z.1*v.1) + k z.1*(-v.2) at h₂
  rw [hU] at h₂
  exact Prod.ext hU (neg_injective (mul_left_cancel₀ hn.ne (add_left_cancel h₂)))

private theorem openPartialHomeomorph_fderiv_symm_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) {z : Plane} (hz : z ∈ e.target)
    (h₁ : DifferentiableAt ℝ e.symm z) (h₂ : DifferentiableAt ℝ e (e.symm z)) :
    Injective (fderiv ℝ e.symm z) := by
  have hN : ∀ᶠ z' in 𝓝 z, z' ∈ e.target := e.open_target.mem_nhds hz
  have hEq : (e ∘ e.symm) =ᶠ[𝓝 z] id := hN.mono (fun _ hw ↦ e.right_inv hw)
  have hD := (h₂.hasFDerivAt.comp z h₁.hasFDerivAt).congr_of_eventuallyEq hEq.symm
  have hId := hD.unique (hasFDerivAt_id z)
  intro x y he
  have hx := congrArg (fun f : Plane →L[ℝ] Plane ↦ f x) hId
  have hy := congrArg (fun f : Plane →L[ℝ] Plane ↦ f y) hId
  change fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z x) = x at hx
  change fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z y) = y at hy
  rw [he,hy] at hx
  exact hx.symm

/-- The entire square is a genuine embedded smooth collar band. The
parametrization extends smoothly to an open neighborhood of the closed
square, and its differential is injective at every point of the square,
including all four corners. -/
public theorem materialChordBand_smooth_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} (hn : n ≠ 0)
    (e : OpenPartialHomeomorph E Plane)
    (he : ContDiffOn ℝ n e e.source) (hei : ContDiffOn ℝ n e.symm e.target)
    (p q : E) (hChord : MapsTo (lineMap p q) I e.source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (e (lineMap p q u)).1) t)
    (hHeight : ∀ t ∈ I, (e (lineMap p q t)).2 < 0)
    (hBand : ∀ t ∈ I, {(e (lineMap p q t)).1} ×ˢ Icc (e (lineMap p q t)).2 0 ⊆ e.target) :
    ∃ U : Set Plane, IsOpen U ∧ Square ⊆ U ∧
      ContDiffOn ℝ n (materialChordBand e p q) U ∧
      IsClosedEmbedding (fun z : Square ↦ materialChordBand e p q z.val) ∧
      (∀ z ∈ Square, Injective (fderiv ℝ (materialChordBand e p q) z)) ∧
      materialChordBand e p q '' Square = materialChordBandRegion e p q := by
  let l : ℝ →ᵃ[ℝ] E := lineMap p q
  let C := e ∘ l
  let J := l ⁻¹' e.source
  let h := Prod.fst ∘ C
  let k := Prod.snd ∘ C
  let F := chordBandCoordinate h k
  let W := J ×ˢ (univ : Set ℝ)
  let U := W ∩ F ⁻¹' e.target
  let P := materialChordBand e p q
  have hJ : IsOpen J := e.open_source.preimage lineMap_continuous
  have hW : IsOpen W := hJ.prod isOpen_univ
  have hC : ContDiffOn ℝ n C J :=
    he.comp (AffineMap.contDiff_lineMap p q).contDiffOn (fun _ ht ↦ ht)
  have hh : ContDiffOn ℝ n h J := contDiff_fst.comp_contDiffOn hC
  have hk : ContDiffOn ℝ n k J := contDiff_snd.comp_contDiffOn hC
  have hF : ContDiffOn ℝ n F W := by
    have hh' := hh.comp contDiff_fst.contDiffOn (fun z hz ↦ (show z ∈ W from hz).1)
    have hk' := hk.comp contDiff_fst.contDiffOn (fun z hz ↦ (show z ∈ W from hz).1)
    exact hh'.prodMk ((contDiffOn_const.sub contDiff_snd.contDiffOn).mul hk')
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hW e.open_target
  have hFU (z : Plane) (hz : z ∈ Square) : F z ∈ e.target := by
    apply hBand z.1 hz.1
    exact ⟨rfl,chordBand_height_mem (hHeight z.1 hz.1).le hz.2⟩
  have hSU : Square ⊆ U := fun z hz ↦ ⟨⟨hChord hz.1,mem_univ _⟩,hFU z hz⟩
  have hP : ContDiffOn ℝ n P U :=
    hei.comp (hF.mono inter_subset_left) (fun _ hz ↦ hz.2)
  have hRead (z : Plane) (hz : z ∈ Square) : e (P z) = F z :=
    e.right_inv (hFU z hz)
  have hMono : StrictMonoOn h I :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hh.continuousOn.mono hChord)
      (fun t ht ↦ hLong t (interior_subset ht))
  have hInj : InjOn P Square := by
    intro z hz w hw heq
    have hew : F z = F w := (hRead z hz).symm.trans ((congrArg e heq).trans (hRead w hw))
    have hLongEq : (F z).1 = (F w).1 := congrArg (Prod.fst : Plane → ℝ) hew
    have hx : z.1 = w.1 := hMono.injOn hz.1 hw.1 hLongEq
    have hy : (1-z.2)*k z.1 = (1-w.2)*k w.1 := congrArg Prod.snd hew
    rw [← hx] at hy
    have hEq := mul_right_cancel₀ (hHeight z.1 hz.1).ne hy
    exact Prod.ext hx (by linarith)
  have hCompact : IsCompact Square := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace Square := isCompact_iff_compactSpace.mp hCompact
  have hEmb : IsClosedEmbedding (fun z : Square ↦ P z.val) :=
    (hP.continuousOn.mono hSU).domRestrict.isClosedEmbedding
      (fun u v hu ↦ Subtype.ext (hInj u.property v.property hu))
  have hDiff (z : Plane) (hz : z ∈ Square) : Injective (fderiv ℝ P z) := by
    have hHz := (hh.contDiffAt (hJ.mem_nhds (hChord hz.1))).differentiableAt hn
    have hKz := (hk.contDiffAt (hJ.mem_nhds (hChord hz.1))).differentiableAt hn
    have hFD := (hF.contDiffAt (hW.mem_nhds (hSU hz).1)).differentiableAt hn
    have hID := (hei.contDiffAt (e.open_target.mem_nhds (hFU z hz))).differentiableAt hn
    have hED := (he.contDiffAt (e.open_source.mem_nhds (e.map_target (hFU z hz)))).differentiableAt hn
    change Injective (fderiv ℝ (e.symm ∘ F) z)
    rw [fderiv_comp z hID hFD]
    exact (openPartialHomeomorph_fderiv_symm_injective e (hFU z hz) hID hED).comp
      (fderiv_chordBandCoordinate_injective hHz hKz (hLong z.1 hz.1) (hHeight z.1 hz.1))
  refine ⟨U,hU,hSU,hP,hEmb,hDiff,?_⟩
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨e.map_target (hFU z hz),z.1,hz.1,?_⟩
    change (e (P z)).1 = h z.1 ∧ (e (P z)).2 ∈ Icc (k z.1) 0
    rw [hRead z hz]
    exact ⟨rfl,chordBand_height_mem (hHeight z.1 hz.1).le hz.2⟩
  · rintro y ⟨hy,t,ht,hY,hV⟩
    let v := (e y).2
    have hNeg : k t < 0 := hHeight t ht
    have hRatio : v / k t ∈ I := by
      refine ⟨(le_div_iff_of_neg hNeg).mpr ?_,(div_le_iff_of_neg hNeg).mpr ?_⟩
      · simpa only [zero_mul] using hV.2
      · rw [one_mul]
        exact hV.1
    let s := 1-v/k t
    have hs : s ∈ I := ⟨sub_nonneg.mpr hRatio.2,sub_le_self _ hRatio.1⟩
    refine ⟨(t,s),⟨ht,hs⟩,?_⟩
    have hFy : F (t,s) = e y := by
      refine Prod.ext ?_ ?_
      · exact hY.symm
      · change (1-(1-v/k t))*k t = v
        rw [sub_sub_cancel,div_mul_cancel₀ _ hNeg.ne]
    change e.symm (F (t,s)) = y
    rw [hFy,e.left_inv hy]


/-- The inner edge is the exact affine chord and the outer edge is
the genuine zero section over its longitudinal coordinate. -/
public theorem materialChordBand_horizontal_edges
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q : E) (t : ℝ)
    (ht : lineMap p q t ∈ e.source) :
    materialChordBand e p q (t,0) = lineMap p q t ∧
    materialChordBand e p q (t,1) = e.symm ((e (lineMap p q t)).1,0) := by
  constructor
  · simpa [materialChordBand,chordBandCoordinate] using e.left_inv ht
  · simp [materialChordBand,chordBandCoordinate]

/-- Bands over consecutive chords agree along their full material
normal edge at the shared vertex. This includes a polygon corner,
where the two chord directions may differ. -/
public theorem materialChordBand_consecutive_seam
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q r : E) (s : ℝ) :
    materialChordBand e p q (1,s) = materialChordBand e q r (0,s) := by
  simp [materialChordBand,chordBandCoordinate]

/-- Passing to a refined chord commutes with the actual material
interpolation. The new inner seam is precisely its affine subsegment,
with no change to the collar coordinate. -/
public theorem materialChordBand_refine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q : E) (a b t s : ℝ) :
    materialChordBand e (lineMap p q a) (lineMap p q b) (t,s) =
      materialChordBand e p q (lineMap a b t,s) := by
  have hEq := (lineMap p q).apply_lineMap a b t
  simp only [materialChordBand,chordBandCoordinate,Function.comp_apply]
  rw [← hEq]

private theorem chordBandSquare_triangle_overlap :
    Δ ∩ radialWedgeFlip '' Δ = (fun t : ℝ ↦ (t,1-t)) '' I := by
  ext z
  constructor
  · rintro ⟨hz,⟨w,hw,rfl⟩⟩
    have hi := (mem_triangle_iff.mp hz).2.2
    have hW := (mem_triangle_iff.mp hw).2.2
    have hi' : (1-w.1)+(1-w.2) ≤ 1 := hi
    have hS := triangle_subset_wedgeSquare hz
    refine ⟨(radialWedgeFlip w).1,hS.1,Prod.ext rfl ?_⟩
    change 1-(1-w.1) = 1-w.2
    linarith
  · rintro ⟨t,ht,rfl⟩
    have hD : (t,1-t) ∈ Δ :=
      mem_triangle_iff.mpr ⟨ht.1,sub_nonneg.mpr ht.2,by linarith⟩
    have hD' : (1-t,t) ∈ Δ :=
      mem_triangle_iff.mpr ⟨sub_nonneg.mpr ht.2,ht.1,by linarith⟩
    exact ⟨hD,⟨(1-t,t),hD',by simp [radialWedgeFlip]⟩⟩

/-- Each straight chord below a smooth real collar gives two genuine
smooth nondegenerate triangle charts covering its entire closed band.
Their intersection is exactly the shared diagonal. Each triangle
has a smooth extension across its closed parameter boundary. -/
public theorem materialChordBand_two_triangles
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} (hn : n ≠ 0)
    (e : OpenPartialHomeomorph E Plane)
    (he : ContDiffOn ℝ n e e.source) (hei : ContDiffOn ℝ n e.symm e.target)
    (p q : E) (hChord : MapsTo (lineMap p q) I e.source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (e (lineMap p q u)).1) t)
    (hHeight : ∀ t ∈ I, (e (lineMap p q t)).2 < 0)
    (hBand : ∀ t ∈ I, {(e (lineMap p q t)).1} ×ˢ Icc (e (lineMap p q t)).2 0 ⊆ e.target) :
    let P := materialChordBand e p q
    let Q := P ∘ radialWedgeFlip
    ((∀ f ∈ ({P,Q} : Set (Plane → E)), ∃ U : Set Plane, IsOpen U ∧ Δ ⊆ U ∧
      ContDiffOn ℝ n f U ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
      ∀ z ∈ Δ, Injective (fderiv ℝ f z))) ∧
      P '' Δ ∪ Q '' Δ = materialChordBandRegion e p q ∧
      P '' Δ ∩ Q '' Δ = (fun t : ℝ ↦ P (t,1-t)) '' I ∧
      ∀ t : ℝ, P (1-t,t) = Q (t,1-t) := by
  intro P Q
  obtain ⟨U,hU,hSU,hC,hEmb,hD,hImage⟩ :=
    materialChordBand_smooth_embedding hn e he hei p q hChord hLong hHeight hBand
  have hInj : InjOn P Square := fun x hx y hy heq ↦
    congrArg Subtype.val (hEmb.injective (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) heq)
  have hTri : (Δ : Set Plane) ⊆ Square := triangle_subset_wedgeSquare
  have hFlip (z : Plane) (hz : z ∈ Δ) : radialWedgeFlip z ∈ Square :=
    radialWedgeFlip_square (hTri hz)
  have hF : ContDiff ℝ n radialWedgeFlip := by unfold radialWedgeFlip; fun_prop
  let : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  have hPEmbed (f : Plane → E) (hcont : ContinuousOn f Δ) (hinj : InjOn f Δ) :
      IsClosedEmbedding (fun z : Δ ↦ f z.val) := hcont.domRestrict.isClosedEmbedding
    (fun u v h ↦ Subtype.ext (hinj u.property v.property h))
  have hQImage : P '' (radialWedgeFlip '' Δ) = Q '' Δ := image_image _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · rintro f (rfl | rfl)
    · refine ⟨U,hU,hTri.trans hSU,hC,hPEmbed _ (hC.continuousOn.mono (hTri.trans hSU))
        (hInj.mono hTri),fun z hz ↦ hD z (hTri hz)⟩
    · let V := radialWedgeFlip ⁻¹' U
      have hV : IsOpen V := hU.preimage hF.continuous
      have hMap : Δ ⊆ V := fun z hz ↦ hSU (hFlip z hz)
      have hCV : ContDiffOn ℝ n Q V := hC.comp hF.contDiffOn (fun _ hz ↦ hz)
      have hQI : InjOn Q Δ := fun x hx y hy hEq ↦
        radialWedgeFlip_injective (hInj (hFlip x hx) (hFlip y hy) hEq)
      refine ⟨V,hV,hMap,hCV,hPEmbed _ (hCV.continuousOn.mono hMap) hQI,?_⟩
      intro z hz
      have hD₁ := (hC.contDiffAt (hU.mem_nhds (hSU (hFlip z hz)))).differentiableAt hn
      have hD₂ := hF.differentiable hn z
      change Injective (fderiv ℝ (P ∘ radialWedgeFlip) z)
      rw [fderiv_comp z hD₁ hD₂,radialWedgeFlip_fderiv]
      exact (hD _ (hFlip z hz)).comp neg_injective
  · change P '' Δ ∪ (P ∘ radialWedgeFlip) '' Δ = _
    rw [← hQImage,← image_union,← radialWedgeSquare_eq_two_triangles]
    exact hImage
  · change P '' Δ ∩ (P ∘ radialWedgeFlip) '' Δ = _
    have hFsub : radialWedgeFlip '' Δ ⊆ Square := by rintro _ ⟨z,hz,rfl⟩; exact hFlip z hz
    rw [← hQImage,← hInj.image_inter hTri hFsub,chordBandSquare_triangle_overlap]
    exact image_image _ _ _
  · intro t
    have h : radialWedgeFlip (t,1-t) = (1-t,t) := by simp [radialWedgeFlip]
    exact (congrArg P h).symm


/-- All geometric inputs to the smooth triangle construction are
inherited by an oriented nontrivial refined chord. The input
hypotheses are tested on the original actual full chord. -/
public theorem materialChordBand_refined_geometric_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q : E)
    (hChord : MapsTo (lineMap p q) I e.source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (e (lineMap p q u)).1) t)
    (hHeight : ∀ t ∈ I, (e (lineMap p q t)).2 < 0)
    (hBand : ∀ t ∈ I, {(e (lineMap p q t)).1} ×ˢ Icc (e (lineMap p q t)).2 0 ⊆ e.target)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    let l := lineMap (lineMap p q a) (lineMap p q b)
    MapsTo l I e.source ∧
    (∀ t ∈ I, 0 < deriv (fun u ↦ (e (l u)).1) t) ∧
    (∀ t ∈ I, (e (l t)).2 < 0) ∧
    ∀ t ∈ I, {(e (l t)).1} ×ˢ Icc (e (l t)).2 0 ⊆ e.target := by
  intro l
  have hPar (t : ℝ) (ht : t ∈ I) : lineMap a b t ∈ I :=
    (convex_Icc _ _).lineMap_mem ha hb ht
  have hAffine (t : ℝ) : l t = lineMap p q (lineMap a b t) :=
    ((lineMap p q).apply_lineMap a b t).symm
  refine ⟨fun t ht ↦ hAffine t ▸ hChord (hPar t ht),
    fun t ht ↦ deriv_longitudinal_refined_chord_pos (Prod.fst ∘ e) p q hLong ha hb hab t ht,
    fun t ht ↦ hAffine t ▸ hHeight _ (hPar t ht),
    fun t ht ↦ hAffine t ▸ hBand _ (hPar t ht)⟩

/-- In one real longitudinal collar the entire intersection of
successive strips is their actual common normal face. This controls
the full image, also when the chord directions at the seam differ. -/
public theorem materialChordBandRegions_consecutive_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (p q r : E)
    (hL : ∀ t ∈ I, 0 < deriv (fun u ↦ (e (lineMap p q u)).1) t)
    (hR : ∀ t ∈ I, 0 < deriv (fun u ↦ (e (lineMap q r u)).1) t)
    (hSeam : {(e q).1} ×ˢ Icc (e q).2 0 ⊆ e.target) :
    materialChordBandRegion e p q ∩ materialChordBandRegion e q r =
      e.symm '' ({(e q).1} ×ˢ Icc (e q).2 0) := by
  have hMono (f : ℝ → ℝ) (hf : ∀ t ∈ I, 0 < deriv f t) : StrictMonoOn f I :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht ↦ (differentiableAt_of_deriv_ne_zero (hf t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (interior_subset ht))
  have hA := hMono _ hL
  have hB := hMono _ hR
  have h₀ : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  ext y
  constructor
  · rintro ⟨⟨hy,t,ht,hyT,hyL⟩,⟨_,s,hs,hyS,_⟩⟩
    have hle := hA.monotoneOn ht h₁ ht.2
    have hge := hB.monotoneOn h₀ hs hs.1
    change (e (lineMap p q t)).1 ≤ (e (lineMap p q 1)).1 at hle
    change (e (lineMap q r 0)).1 ≤ (e (lineMap q r s)).1 at hge
    rw [lineMap_apply_one,← hyT] at hle
    rw [lineMap_apply_zero,← hyS] at hge
    have hMid : (e y).1 = (e q).1 := le_antisymm hle hge
    have hT : t = 1 := hA.injOn ht h₁ (by simpa only [lineMap_apply_one] using hyT.symm.trans hMid)
    refine ⟨e y,⟨hMid,?_⟩,e.left_inv hy⟩
    simpa only [hT,lineMap_apply_one] using hyL
  · rintro ⟨z,hz,rfl⟩
    have hE := e.right_inv (hSeam hz)
    have hSrc := e.map_target (hSeam hz)
    constructor
    · exact ⟨hSrc,1,h₁,by simpa only [hE,lineMap_apply_one] using mem_singleton_iff.mp hz.1,
        by simpa only [hE,lineMap_apply_one] using hz.2⟩
    · exact ⟨hSrc,0,h₀,by simpa only [hE,lineMap_apply_zero] using mem_singleton_iff.mp hz.1,
        by simpa only [hE,lineMap_apply_zero] using hz.2⟩

end LeanGeometry.Ilmanen1995
