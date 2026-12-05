module

public import LeanGeometry.Ilmanen1995.StoredPhaseChordTriangles
public import LeanGeometry.Ilmanen1995.PhaseCorrectedChordPanel
import all LeanGeometry.Ilmanen1995.SmoothChordBands -- overlap of the parameter triangles
import all LeanGeometry.Ilmanen1995.RadialWedgeTriangles -- closed square subdivision
import all LeanGeometry.Ilmanen1995.RadialWedgeOrientation -- differential of the half-turn

/-! # Annular triangles with exact parameters on both boundary edges -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => I ×ˢ I
local notation "Δ" => standardCoordinateTriangle

/-- An embedded regular square has two nondegenerate triangle charts whose closed
images meet exactly along the common diagonal. -/
public theorem closedSquareEmbedding_two_triangles
    {R : Plane → ℂ} {U : Set Plane} (hU : IsOpen U) (hSq : Square ⊆ U)
    (hC : ContDiffOn ℝ 2 R U) (hEmb : IsClosedEmbedding (fun z : Square ↦ R z.val))
    (hD : ∀ z ∈ Square, Injective (fderiv ℝ R z)) :
    let Q := R ∘ radialWedgeFlip
    ((∀ f ∈ ({R,Q} : Set (Plane → ℂ)), ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧
      ContDiffOn ℝ 2 f V ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
      ∀ z ∈ Δ, Injective (fderiv ℝ f z))) ∧
    (R '' Δ ∪ Q '' Δ = R '' Square) ∧
    (R '' Δ ∩ Q '' Δ = (fun t : ℝ ↦ R (t,1-t)) '' I) ∧
    ∀ t : ℝ, R (1-t,t) = Q (t,1-t) := by
  intro Q
  have hInj : InjOn R Square := fun x hx y hy heq ↦
    congrArg Subtype.val (hEmb.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) heq)
  have hTri : (Δ : Set Plane) ⊆ Square := triangle_subset_wedgeSquare
  have hFlip (z : Plane) (hz : z ∈ Δ) : radialWedgeFlip z ∈ Square :=
    radialWedgeFlip_square (hTri hz)
  have hF : ContDiff ℝ 2 radialWedgeFlip := by unfold radialWedgeFlip; fun_prop
  let : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  have hEmb' (f : Plane → ℂ) (hcont : ContinuousOn f Δ) (hinj : InjOn f Δ) :
      IsClosedEmbedding (fun z : Δ ↦ f z.val) :=
    hcont.domRestrict.isClosedEmbedding (fun u v h ↦ Subtype.ext (hinj u.property v.property h))
  have hQImage : R '' (radialWedgeFlip '' Δ) = Q '' Δ := image_image _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · rintro f (rfl | rfl)
    · exact ⟨U,hU,hTri.trans hSq,hC,hEmb' _ (hC.continuousOn.mono (hTri.trans hSq))
        (hInj.mono hTri),fun z hz ↦ hD z (hTri hz)⟩
    · let V := radialWedgeFlip ⁻¹' U
      have hV : IsOpen V := hU.preimage hF.continuous
      have hMap : Δ ⊆ V := fun z hz ↦ hSq (hFlip z hz)
      have hCV : ContDiffOn ℝ 2 Q V := hC.comp hF.contDiffOn (fun _ hz ↦ hz)
      have hQI : InjOn Q Δ := fun x hx y hy hEq ↦
        radialWedgeFlip_injective (hInj (hFlip x hx) (hFlip y hy) hEq)
      refine ⟨V,hV,hMap,hCV,hEmb' _ (hCV.continuousOn.mono hMap) hQI,?_⟩
      intro z hz
      have hD₁ := (hC.contDiffAt (hU.mem_nhds (hSq (hFlip z hz)))).differentiableAt (by decide)
      have hD₂ := hF.differentiable (by decide) z
      change Injective (fderiv ℝ (R ∘ radialWedgeFlip) z)
      rw [fderiv_comp z hD₁ hD₂,radialWedgeFlip_fderiv]
      exact (hD _ (hFlip z hz)).comp neg_injective
  · rw [← hQImage,← image_union,← radialWedgeSquare_eq_two_triangles]
    rfl
  · have hFsub : radialWedgeFlip '' Δ ⊆ Square := by rintro _ ⟨z,hz,rfl⟩; exact hFlip z hz
    rw [← hQImage,← hInj.image_inter hTri hFsub,chordBandSquare_triangle_overlap]
    exact image_image _ _ _
  · intro t
    have h : radialWedgeFlip (t,1-t) = (1-t,t) := by simp [radialWedgeFlip]
    exact (congrArg R h).symm

/-- Every sufficiently short panel of a genuine smooth collar has two
nondegenerate (C^2) triangle charts meeting along their exact common diagonal. Its inner trace is the original affine chord and its
outer trace uses the *same affine longitudinal parameter* on the actual
stored phase. The displacement at either vertex is unchanged pointwise. -/
public theorem exists_phaseCorrected_short_chordBand_twoTriangles
    (e : OpenPartialHomeomorph ℂ Plane)
    (he : ContDiffOn ℝ 2 e e.source) (hei : ContDiffOn ℝ 2 e.symm e.target)
    {x h : ℝ} (hh : h < 0) (hTrack : {x} ×ˢ Icc h 0 ⊆ e.target) :
    let γ (t : ℝ) := e.symm (t,h)
    let β (t : ℝ) := e.symm (t,0)
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Metric.ball x ε, ∀ b ∈ Metric.ball x ε, a < b →
      let c := lineMap (γ a) (γ b)
      ∃ R : Plane → ℂ,
        let Q := R ∘ radialWedgeFlip
        ((∀ f ∈ ({R,Q} : Set (Plane → ℂ)), ∃ U : Set Plane, IsOpen U ∧ Δ ⊆ U ∧
          ContDiffOn ℝ 2 f U ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
          ∀ z ∈ Δ, Injective (fderiv ℝ f z))) ∧
        (R '' Δ ∪ Q '' Δ = materialChordBandRegion e (γ a) (γ b)) ∧
        (R '' Δ ∩ Q '' Δ = (fun t : ℝ ↦ R (t,1-t)) '' I) ∧
        (∀ t : ℝ, R (1-t,t) = Q (t,1-t)) ∧
        (∀ t ∈ I, R (t,0) = c t ∧ R (t,1) = β (lineMap a b t)) ∧
        ∀ s : ℝ, R (0,s) = e.symm (a,(1-s)*h) ∧ R (1,s) = e.symm (b,(1-s)*h) := by
  intro γ β
  obtain ⟨ε₁,hε₁,hGeom⟩ := exists_short_chordBand_geometry e he hei hh hTrack
  obtain ⟨ε₂,hε₂,hTriangles⟩ := exists_short_chordBand_twoTriangles e he hei hh hTrack
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have h₁ : Metric.ball x ε ⊆ Metric.ball x ε₁ := Metric.ball_subset_ball (min_le_left ..)
  have h₂ : Metric.ball x ε ⊆ Metric.ball x ε₂ := Metric.ball_subset_ball (min_le_right ..)
  refine ⟨ε,hε,fun a ha b hb hab ↦ ?_⟩
  intro c
  obtain ⟨_,hMap,hLong,hHeight,hBand⟩ := hGeom a (h₁ ha) b (h₁ hb) hab
  obtain ⟨_,_,_,_,hq0,hq1,hq,hEdges,hSides⟩ := hTriangles a (h₂ ha) b (h₂ hb) hab
  obtain ⟨U,hU,hSq,hC,hEmb,hD,hImage⟩ :=
    materialChordBand_smooth_embedding (by decide) e he hei (γ a) (γ b)
      hMap hLong hHeight hBand
  obtain ⟨R,V,hV,hSV,hRC,hRE,hRD,hRI,hR₀,hR₁,hSidesR⟩ :=
    exists_phaseCorrected_closedChordPanel hU hSq hC hEmb hD
      (fun t ht ↦ (hq t ht).1) (fun t ht ↦ (hq t ht).2) hq0 hq1
      (fun t ↦ β (lineMap a b t)) (fun t ht ↦ (hEdges t ht).2)
  obtain ⟨hTri,hUnion,hInter,hDiag⟩ := closedSquareEmbedding_two_triangles hV hSV hRC hRE hRD
  refine ⟨R,hTri,hUnion.trans (hRI.trans hImage),hInter,hDiag,fun t ht ↦ ?_,fun s ↦ ?_⟩
  · exact ⟨(hR₀ t).trans (hEdges t ht).1,hR₁ t ht⟩
  · exact ⟨(hSidesR s).1.trans (hSides s).1,(hSidesR s).2.trans (hSides s).2⟩

end LeanGeometry.Ilmanen1995
