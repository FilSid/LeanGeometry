module

public import LeanGeometry.Ilmanen1995.SharpMaterialRadialAbsorption
public import LeanGeometry.Ilmanen1995.NativeSphereFenchelMajorant
public import LeanGeometry.Ilmanen1995.RegularBallExteriorCurvatureIdentity
public import LeanGeometry.Ilmanen1995.RadialKernelManifoldRegularity
import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeInward
import all LeanGeometry.Ilmanen1995.RegularComplementaryCut
import Mathlib.Tactic.Linarith

/-! # Ilmanen's local curvature estimate on proper immersed material surfaces -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold unitInterval InnerProductSpace

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J°" => Ioo (0 : ℝ) 1

set_option maxHeartbeats 1300000 in
/-- Version of (10) for globally proper material surfaces with `0 < ε ≤ 1`
and area control on `(0,R]` in place of `[1,R]`. The topological term counts precisely
the ambient material components meeting the inner unit ball. The global
genus bound also applies to every compact material cut in the proof. -/
public theorem sharp_localCurvatureEstimate
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M] {R D ε : ℝ} (hR : 1 < R) (hD : 0 ≤ D)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ s : ℝ, 0 < s → s ≤ R →
      S.area (S.position ⁻¹' Metric.ball y s) ≤ ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x-y‖ ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        (8 * Real.pi * ((G : ℝ) / 2) -
          8 * Real.pi * ((ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard : ℝ)) +
        24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  classical
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  apply sharp_localCurvatureEstimate_of_ae_curvature_bound K hR hD hε hε₁ hArea
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Ioo (1 : ℝ) R) from measurableSet_Ioo),
    ae_restrict_of_ae (s := Ioo (1 : ℝ) R) (K.ae_regularBallInputs hn hρ),
    K.ae_integrable_radialCurvatureMajorant (R := R)] with r hr hReg hMajorant
  obtain ⟨hFull,hChart,hLevel⟩ := hReg hr.1
  have hGenus := (materialTwiceCappedGenus_mono (n := n)
    (subset_univ (S.position ⁻¹' Metric.ball y R))).trans hG
  obtain ⟨P,D,F,A,k,path,d,C,EI,EB,mesh,kg,hP,hB,_,hCount,hGcut,hkg,hInt,hCover,hRead,hEq⟩ :=
    S.exists_regularBall_component_curvatureIdentity_exterior y K hn hr.1 hr.2 hFull
      hChart hSmooth hρ hLevel hGenus
  let _ := mesh.finiteBoundarySide C
  let side : EB → C.Triangle × Fin 3 := fun e ↦ mesh.sides.symm (.inr e)
  have hEdge (e : EB) : MapsTo (C.materialEdge (side e)) J° (S.position ⁻¹' Metric.sphere y r) := by
    intro t ht
    have ht' : C.materialEdge (side e) t ∈ ⋃ e : EB, C.materialEdge (side e) '' J° :=
      mem_iUnion.mpr ⟨e,mem_image_of_mem (C.materialEdge (side e)) ht⟩
    exact (hCover ▸ ht').1
  have hRead' (e : EB) (t : ℝ) (ht : t ∈ J°) :
      kg (C.materialEdge (side e) t) =
        geodesicCurvature (S.position ∘ C.materialEdge (side e))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
            (coordinateTriangleEdge (side e).2)) t := by
    rw [geodesicCurvature, C.sphereEdge_conormal_eq_inward_radial
      (zero_lt_one.trans hr.1) (side e) (hEdge e) ht]
    exact hRead e t ht
  have hArc := C.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover K hr.1 hFull mesh hCover
  have hDom := C.ae_geodesicCurvature_le_majorant_nativeBoundaryArclength K hr.1 side hEdge kg hkg hRead'
  rw [show C.nativeBoundaryArclength side = K.exteriorSlice r from hArc] at hDom
  have hKg := integral_mono_ae hInt hMajorant hDom
  have hKS : S.position ⁻¹' Metric.sphere y r ⊆ P.carrier := by
    rw [hP]
    exact preimage_mono Metric.sphere_subset_closedBall
  let eB := subsurfaceBoundaryHomeomorph P hKS hB
  have hBcard : Nat.card (ConnectedComponents P.boundary) =
      Nat.card (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) :=
    Nat.card_congr (connectedComponentsHomeomorph eB).toEquiv
  have hFenchel := K.two_pi_mul_card_components_le_integral_majorant hr.1 hFull hChart hMajorant
  rw [← hBcard] at hFenchel
  let c := Nat.card (ConnectedComponents P.carrier)
  let b := Nat.card (ConnectedComponents P.boundary)
  let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
  let c₀ := (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard
  have hC : (c₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hCount
  have hGr : (g : ℝ) ≤ (G : ℝ) / 2 := by
    have h : (g : ℝ) ≤ ((G : ℚ) / 2 : ℚ) := Rat.cast_le.mpr hGcut
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h
  have hC' := mul_le_mul_of_nonneg_left hC (show 0 ≤ 8 * Real.pi by positivity)
  have hG' := mul_le_mul_of_nonneg_left hGr (show 0 ≤ 8 * Real.pi by positivity)
  change (∫ x in P.carrier, S.secondFundamentalSq x ∂S.area) = _ -
    8 * Real.pi * c + 8 * Real.pi * (g : ℝ) + 4 * Real.pi * b + 2 * ∫ x, kg x ∂K.exteriorSlice r at hEq
  rw [← hP]
  linarith only [hEq,hC',hG',hFenchel,hKg]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
