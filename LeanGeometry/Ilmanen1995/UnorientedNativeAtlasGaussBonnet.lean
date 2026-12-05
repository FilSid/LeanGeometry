module

public import LeanGeometry.Ilmanen1995.UnorientedImmersedTriangleGaussBonnet
public import LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation
public import LeanGeometry.Ilmanen1995.TriangulatedMaterialArea
public import LeanGeometry.Ilmanen1995.MaterialGaussianCurvature
import all LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation -- actual local chart rank
import Mathlib.Tactic.FinCases

/-! # Unoriented native atlas Gauss–Bonnet with actual shared seams -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function InnerProductGeometry MeasureTheory Set
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped BigOperators ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → Plane)

private theorem coordinateTriangleEdge_midpoint_injective :
    Injective (fun j : Fin 3 ↦ coordinateTriangleEdge j (1/2)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [coordinateTriangleEdge] at h

set_option maxHeartbeats 900000 in
/-- Assemble Gauss–Bonnet on a finite actual native atlas triangulation.
Faces may have either orientation in their own charts. A paired material
edge may have the same parameter or the reversed parameter; in both
cases the actual disjoint face interiors give opposite inward conormals.
The angles are the numerical ambient angles of the two incident physical
curves. -/
public theorem integral_gaussianCurvature_add_boundary_of_unoriented_local_atlas_faces
    {M E T EI EB VI VB : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]
    (S : ProperImmersedSurfaceSlice M E) (idx : T → ℕ)
    (q : T → Plane → Plane) (hq : ∀ i, ContDiff ℝ 2 (q i))
    (hInj : ∀ i, InjOn (q i) Δ)
    (hRank : ∀ i z, z ∈ Δ → Injective (fderiv ℝ (q i) z))
    (hSmooth : ∀ i, ∃ U : Set Plane, IsOpen U ∧ q i '' Δ ⊆ U ∧
      U ⊆ (S.charts (idx i)).target ∧ ContDiffOn ℝ 3 (S.position ∘ S.inverse (idx i)) U)
    (hDisjoint : Pairwise (Disjoint on fun i ↦ (S.inverse (idx i) ∘ q i) '' interior Δ))
    (cut : Set M) (hInside : cut ⊆ ⋃ i, (S.inverse (idx i) ∘ q i) '' Δ)
    (hRemoved : (⋃ i, (S.inverse (idx i) ∘ q i) '' Δ) \ cut ⊆
      ⋃ i, (S.inverse (idx i) ∘ q i) '' frontier Δ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) :
    let face (i : T) := S.inverse (idx i) ∘ q i
    let edge (c : T × Fin 3) := face c.1 ∘ coordinateTriangleEdge c.2
    let normal (c : T × Fin 3) :=
      planarImmersionPathConormal (S.position ∘ face c.1) (coordinateTriangleEdge c.2)
    let angles (c : T × Fin 3) := angle (-(deriv (S.position ∘ edge c) 1))
      (deriv (S.position ∘ edge (c.1,c.2+1)) 0)
    (∀ e : EI,
      let a := sides.symm (.inl (e,0))
      let b := sides.symm (.inl (e,1))
      EqOn (edge b) (edge a) J ∨ EqOn (edge b) (fun t ↦ edge a (1-t)) J) →
    (∀ v : VI, vertexAngleSum vertex angles (.inl v) = 2 * Real.pi) →
    (∀ v : VB, vertexAngleSum vertex angles (.inr v) = Real.pi) →
    (∫ x in cut, S.gaussianCurvature x ∂S.area) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (S.position ∘ edge (sides.symm (.inr e)))
          (normal (sides.symm (.inr e))) s) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  classical
  intro face edge normal angles hSeam hInt hBd
  let F (i : T) := S.position ∘ S.inverse (idx i)
  let a (i : T) := S.charts (idx i)
  let p (i : T) := S.inverse (idx i)
  let piece (i : T) := face i '' Δ
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  choose U hU hQU hUT hFU using hSmooth
  have hMapU (i : T) : MapsTo (q i) Δ (U i) :=
    fun z hz ↦ hQU i (mem_image_of_mem _ hz)
  have hMap (i : T) : MapsTo (q i) Δ (a i).target :=
    (hMapU i).mono_right (hUT i)
  have hQCmp (i : T) : IsCompact (q i '' Δ) :=
    isCompact_standardCoordinateTriangle.image (hq i).continuous
  have hS (i : T) := S.smooth (idx i)
  have hMu (i : T) := S.area_chart (idx i)
  have hInv (i : T) := S.inverse_eq (idx i)
  have hMeas (i : T) := S.inverseMeasurable (idx i)
  have hK := S.continuous_gaussianCurvature
  obtain ⟨hPiece,hOverlap⟩ := compact_aedisjoint_material_triangle_images
    S.area a p hMeas hInv F hMu q (fun i ↦ ((hq i).differentiable (by decide)).differentiableOn) hMap hDisjoint
  have hAreaEq (i : T) :
      (∫ x in piece i, S.gaussianCurvature x ∂S.area) =
        ∫ z in q i '' Δ, planarImmersionGaussCurvature (F i) z
          ∂volume.withDensity (coareaAreaDensity (F i) (U i)) := by
    have hCoord : piece i = p i '' (q i '' Δ) := Set.image_comp (p i) (q i) Δ
    rw [hCoord,integral_material_chart_image_eq_integral_surfaceDensity S.area (a i) (p i)
      (hMeas i) (hInv i) (F i) ((hS i).of_le (by decide)) (hMu i) (hQCmp i)
      (hQU i |>.trans (hUT i)) _ hK.measurable]
    have hDMeas := measurable_coareaAreaDensity (hU i) ((hFU i).of_le (by decide))
    have hQMeas := (hQCmp i).isClosed.measurableSet
    have hDfin : ∀ᵐ z ∂(volume : Measure Plane).restrict (q i '' Δ),
        coareaAreaDensity (F i) (U i) z < ⊤ := by
      filter_upwards [ae_restrict_mem hQMeas] with z hz
      rw [coareaAreaDensity,indicator_of_mem (hQU i hz)]
      exact ENNReal.ofReal_lt_top
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hDMeas.aemeasurable hDfin _ hQMeas]
    apply setIntegral_congr_fun hQMeas
    intro z hz
    change S.gaussianCurvature (p i z) * surfaceDensity (F i) frame z =
      (coareaAreaDensity (F i) (U i) z).toReal • planarImmersionGaussCurvature (F i) z
    have hDensityNonneg : 0 ≤ surfaceDensity (F i) frame z := Real.sqrt_nonneg _
    rw [show S.gaussianCurvature (p i z) = planarImmersionGaussCurvature (F i) z from
      S.gaussianCurvature_eq_chart (hUT i (hQU i hz)),
      coareaAreaDensity,indicator_of_mem (hQU i hz),ENNReal.toReal_ofReal hDensityNonneg,
      smul_eq_mul,mul_comm]
  let density (c : T × Fin 3) := signedGeodesicEdgeDensity (S.position ∘ edge c) (normal c)
  have hFace (i : T) :
      (∫ x in piece i, S.gaussianCurvature x ∂S.area) +
        (∑ j : Fin 3, ∫ t in (0 : ℝ)..1, density (i,j) t) +
        (∑ j : Fin 3, (Real.pi-angles (i,j))) = 2*Real.pi := by
    rw [hAreaEq]
    exact integral_gaussBonnet_unoriented_immersedTriangle (hU i) (hFU i) (hq i)
      (hInj i) (hMapU i) (fun x hx ↦ native_chart_immersion S (idx i) (hUT i (hQU i hx))) (hRank i)
  let inside (e : EI) := density (sides.symm (.inl (e,0)))
  let outside (e : EB) := density (sides.symm (.inr e))
  have hReverse (t : ℝ) (ht : t ∈ J) : 1-t ∈ J :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hCancel (e : EI) :
      (∫ t in (0 : ℝ)..1, density (sides.symm (.inl (e,1))) t) =
        -(∫ t in (0 : ℝ)..1, inside e t) := by
    let c := sides.symm (.inl (e,1))
    let d := sides.symm (.inl (e,0))
    have hPair : EqOn (edge c) (edge d) J ∨ EqOn (edge c) (fun t ↦ edge d (1-t)) J := hSeam e
    have hMid : (1/2 : ℝ) ∈ J := by norm_num
    have hMidEq : edge c (1/2) = edge d (1/2) := by
      rcases hPair with hE | hR
      · exact hE hMid
      · have he := hR hMid
        change edge c (1/2) = edge d (1-(1/2)) at he
        rwa [show 1-(1/2 : ℝ) = 1/2 by norm_num] at he
    have hDiff : c.1 ≠ d.1 := by
      intro he
      change face c.1 (coordinateTriangleEdge c.2 (1/2)) =
        face d.1 (coordinateTriangleEdge d.2 (1/2)) at hMidEq
      rw [he] at hMidEq
      have hCell := (native_face_continuousOn_and_injOn S (idx d.1) (hMap d.1)
        (fun z _ ↦ (hq d.1).contDiffAt (x := z)) (hInj d.1)).2
      have hSide : c.2 = d.2 := coordinateTriangleEdge_midpoint_injective
        (hCell (coordinateTriangleEdge_mem c.2 hMid) (coordinateTriangleEdge_mem d.2 hMid) hMidEq)
      exact (show (1 : Fin 2) ≠ 0 by decide)
        (congrArg Prod.snd (Sum.inl.inj (sides.symm.injective (Prod.ext he hSide : c = d))))
    have hSame : edge c '' J = edge d '' J := by
      rcases hPair with hE | hR
      · exact hE.image_eq
      · ext x
        constructor
        · rintro ⟨t,ht,rfl⟩
          exact ⟨1-t,hReverse _ ht,(hR ht).symm⟩
        · rintro ⟨t,ht,rfl⟩
          refine ⟨1-t,hReverse _ ht,(hR (hReverse _ ht)).trans ?_⟩
          change edge d (1-(1-t)) = edge d t
          rw [sub_sub_cancel]
    exact S.native_signedGeodesicEdgeDensity_cancel_of_disjoint_faces (idx c.1) (idx d.1) c.2 d.2
      (hMap c.1) (hMap d.1) (fun z _ ↦ (hq c.1).contDiffAt (x := z))
      (fun z _ ↦ (hq d.1).contDiffAt (x := z)) (hRank c.1) (hRank d.1)
      (hInj c.1) (hInj d.1) (hDisjoint hDiff) hSame
  have hSide (c : T × Fin 3) :
      (∫ t in (0 : ℝ)..1, density c t) = orientedSideIntegral inside outside (sides c) := by
    suffices ∀ w, (∫ t in (0 : ℝ)..1, density (sides.symm w) t) =
        orientedSideIntegral inside outside w by
      simpa only [sides.symm_apply_apply] using this (sides c)
    rintro (⟨e,j⟩ | e)
    · fin_cases j
      · simp only [orientedSideIntegral,Fin.zero_eta,ite_true,inside]
      · have h : (1 : Fin 2) ≠ 0 := by decide
        simpa only [orientedSideIntegral,Fin.mk_one,ite_eq_right h,intervalIntegral_reverse_signed_edge]
          using hCancel e
    · rfl
  have hCut : cut =ᵐ[S.area] ⋃ i, piece i := material_open_cut_ae_eq_of_triangle_cover
    S.area a p hMeas hInv F hMu q (fun i ↦ ((hq i).differentiable (by decide)).differentiableOn) hMap hInside hRemoved
  rw [setIntegral_congr_set hCut]
  exact integral_gauss_add_boundary_eq_euler_of_triangulation_data S.area piece S.gaussianCurvature
    (fun i ↦ (hPiece i).isClosed.measurableSet.nullMeasurableSet) hOverlap
    (hK.continuousOn.integrableOn_compact (isCompact_iUnion hPiece))
    sides inside outside tail hTail vertex angles hInt hBd
    (fun i ↦ by simpa only [← hSide] using hFace i)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
