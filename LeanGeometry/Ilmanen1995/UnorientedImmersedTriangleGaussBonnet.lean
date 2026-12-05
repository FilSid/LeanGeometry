module

public import LeanGeometry.Ilmanen1995.LocalImmersedTriangleGaussBonnet
public import LeanGeometry.Ilmanen1995.ReferenceTriangleReflection
public import LeanGeometry.Ilmanen1995.UnorientedSharedEdgeCancellation
import all LeanGeometry.Ilmanen1995.CurvedTriangleGaussBonnet -- convexity of the reference triangle
import Mathlib.Tactic.FinCases

/-! # Gauss–Bonnet for either orientation of an actual immersed face -/

namespace LeanGeometry.Ilmanen1995

open Function InnerProductGeometry MeasureTheory Set Topology
open scoped ContDiff BigOperators

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "std" => (Module.Basis.finTwoProd ℝ)
local notation "J" => Icc (0 : ℝ) 1

private theorem triangle_det_const_sign {q : Plane → Plane} (hq : ContDiff ℝ 2 q)
    (hRank : ∀ z ∈ Δ, Injective (fderiv ℝ q z)) :
    (∀ z ∈ Δ, 0 < (fderiv ℝ q z).toLinearMap.det) ∨
      (∀ z ∈ Δ, (fderiv ℝ q z).toLinearMap.det < 0) := by
  let d (z : Plane) := (fderiv ℝ q z).toLinearMap.det
  have hCont : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (hq.continuous_fderiv (by norm_num))
  have hConn : IsPreconnected (d '' Δ) :=
    convex_standardCoordinateTriangle.isPreconnected.image d hCont.continuousOn
  have hNZ (z : Plane) (hz : z ∈ Δ) : d z ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr (hRank z hz))
  have h0 : (0 : Plane) ∈ Δ := by norm_num [standardCoordinateTriangle]
  have hb : d 0 ∈ d '' Δ := mem_image_of_mem _ h0
  rcases lt_or_gt_of_ne (hNZ 0 h0) with h | h
  · right
    intro z hz
    by_contra! hn
    obtain ⟨w,hw,hw0⟩ := hConn.Icc_subset hb (mem_image_of_mem d hz) ⟨h.le,hn⟩
    exact hNZ w hw hw0
  · left
    intro z hz
    by_contra! hn
    obtain ⟨w,hw,hw0⟩ := hConn.Icc_subset (mem_image_of_mem d hz) hb ⟨hn,h.le⟩
    exact hNZ w hw hw0

private theorem integral_gaussBonnet_positive_reference_face
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    {q : Plane → Plane} (hq : ContDiff ℝ 2 q) (hInj : InjOn q Δ)
    (hMap : MapsTo q Δ U) (hImm : ∀ x ∈ q '' Δ, Injective (fderiv ℝ F x))
    (hPos : ∀ z ∈ Δ, 0 < (fderiv ℝ q z).toLinearMap.det) :
    let G := F ∘ q
    let γ (i : Fin 3) := G ∘ coordinateTriangleEdge i
    (∫ z in q '' Δ, planarImmersionGaussCurvature F z
      ∂volume.withDensity (coareaAreaDensity F U)) +
      (∑ i : Fin 3, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i)
        (planarImmersionPathConormal G (coordinateTriangleEdge i)) t) +
      (∑ i : Fin 3, (Real.pi - angle (-(deriv (γ i) 1)) (deriv (γ (i+1)) 0))) = 2*Real.pi := by
  intro G γ
  have hBasis : (⇑std : Fin 2 → Plane) = ![(1,0),(0,1)] := by
    funext i
    fin_cases i <;> simp
  have hPos' (z : Plane) (hz : z ∈ Δ) :
      0 < (std).det (fun i ↦ fderiv ℝ q z (![(1,0),(0,1)] i)) := by
    rw [← hBasis]
    change 0 < (std).det ((fderiv ℝ q z).toLinearMap ∘ std)
    rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one]
    exact hPos z hz
  have h := integral_gaussBonnet_localImmersedTriangle hU hF isOpen_univ (subset_univ Δ)
    hq.contDiffOn hInj hMap hImm hPos'
  have hNorm (i : Fin 3) : EqOn (planarImmersionPathConormal G (coordinateTriangleEdge i))
      (planarImmersionPathConormal F (q ∘ coordinateTriangleEdge i)) J := by
    intro t ht
    let z := coordinateTriangleEdge i t
    have hz := coordinateTriangleEdge_mem i ht
    exact planarImmersionPathConormal_comp_positive_face ((hq.contDiffAt (x := z)).differentiableAt (by decide))
      ((hF.contDiffAt (hU.mem_nhds (hMap hz))).differentiableAt (by decide))
      (hImm (q z) (mem_image_of_mem _ hz)) (hasDerivAt_coordinateTriangleEdge i t).differentiableAt
      (hPos z hz)
  have hArc (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i)
          (planarImmersionPathConormal G (coordinateTriangleEdge i)) t) =
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (F ∘ (q ∘ coordinateTriangleEdge i))
        (planarImmersionPathConormal F (q ∘ coordinateTriangleEdge i)) t :=
    integral_signedGeodesicEdgeDensity_congr (fun _ _ ↦ rfl) (hNorm i)
  simp_rw [hArc]
  exact h

/-- The original face coordinates may independently preserve or reverse
the native chart orientation. A reflection of the reference triangle makes
a negative face positive while preserving its entire physical image,
its actual inward edge integrals, and its corner sum. -/
public theorem integral_gaussBonnet_unoriented_immersedTriangle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    {q : Plane → Plane} (hq : ContDiff ℝ 2 q) (hInj : InjOn q Δ)
    (hMap : MapsTo q Δ U) (hImm : ∀ x ∈ q '' Δ, Injective (fderiv ℝ F x))
    (hRank : ∀ z ∈ Δ, Injective (fderiv ℝ q z)) :
    let G := F ∘ q
    let γ (i : Fin 3) := G ∘ coordinateTriangleEdge i
    (∫ z in q '' Δ, planarImmersionGaussCurvature F z
      ∂volume.withDensity (coareaAreaDensity F U)) +
      (∑ i : Fin 3, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i)
        (planarImmersionPathConormal G (coordinateTriangleEdge i)) t) +
      (∑ i : Fin 3, (Real.pi - angle (-(deriv (γ i) 1)) (deriv (γ (i+1)) 0))) = 2*Real.pi := by
  rcases triangle_det_const_sign hq hRank with hPos | hNeg
  · exact integral_gaussBonnet_positive_reference_face hU hF hq hInj hMap hImm hPos
  let R := referenceTriangleReflection
  let q' := q ∘ R
  have hR (z : Plane) (hz : z ∈ Δ) : R z ∈ Δ :=
    referenceTriangleReflection_image ▸ mem_image_of_mem R hz
  have hq' : ContDiff ℝ 2 q' := hq.comp R.toContinuousLinearMap.contDiff
  have hqInj' : InjOn q' Δ := hInj.comp R.injective.injOn hR
  have hMap' : MapsTo q' Δ U := hMap.comp hR
  have hImage : q' '' Δ = q '' Δ := by
    change (q ∘ R) '' Δ = q '' Δ
    rw [Set.image_comp,referenceTriangleReflection_image]
  have hRdet : R.toLinearEquiv.toLinearMap.det = -1 := referenceTriangleReflection_det
  have hPos' (z : Plane) (hz : z ∈ Δ) : 0 < (fderiv ℝ q' z).toLinearMap.det := by
    change 0 < (fderiv ℝ (q ∘ R) z).toLinearMap.det
    have hRDer : HasFDerivAt (R : Plane → Plane) (R : Plane →L[ℝ] Plane) z :=
      R.toContinuousLinearMap.hasFDerivAt
    rw [fderiv_comp z (hq.differentiable (by decide) (R z)) hRDer.differentiableAt,
      hRDer.fderiv,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
    change 0 < (fderiv ℝ q (R z)).toLinearMap.det * R.toLinearEquiv.toLinearMap.det
    rw [hRdet]
    exact mul_pos_of_neg_of_neg (hNeg _ (hR z hz)) (by norm_num)
  have hFace := integral_gaussBonnet_positive_reference_face hU hF hq' hqInj' hMap'
    (fun x hx ↦ hImm x (hImage ▸ hx)) hPos'
  let H := F ∘ q
  have hH (z : Plane) (hz : z ∈ Δ) : ContDiffAt ℝ 2 H z :=
    (((hF (q z) (hMap hz)).contDiffAt (hU.mem_nhds (hMap hz))).of_le (by decide)).comp z hq.contDiffAt
  have hHR (z : Plane) (hz : z ∈ Δ) : Injective (fderiv ℝ H z) := by
    have hf := ((hF _ (hMap hz)).contDiffAt (hU.mem_nhds (hMap hz))).differentiableAt (by decide)
    change Injective (fderiv ℝ (F ∘ q) z)
    rw [fderiv_comp z hf (hq.differentiable (by decide) z)]
    exact (hImm _ (mem_image_of_mem _ hz)).comp (hRank z hz)
  obtain ⟨hSides,hAngles⟩ := referenceTriangleReflection_preserves_edge_and_corner_sums hH hHR
  change
    (∫ z in q' '' Δ, planarImmersionGaussCurvature F z
      ∂volume.withDensity (coareaAreaDensity F U)) +
      (∑ i : Fin 3, ∫ t in (0 : ℝ)..1,
        signedGeodesicEdgeDensity ((H ∘ R) ∘ coordinateTriangleEdge i)
          (planarImmersionPathConormal (H ∘ R) (coordinateTriangleEdge i)) t) +
      (∑ i : Fin 3, (Real.pi - angle (-(deriv ((H ∘ R) ∘ coordinateTriangleEdge i) 1))
        (deriv ((H ∘ R) ∘ coordinateTriangleEdge (i+1)) 0))) = 2*Real.pi at hFace
  rw [hImage,hSides,hAngles] at hFace
  exact hFace

end LeanGeometry.Ilmanen1995
