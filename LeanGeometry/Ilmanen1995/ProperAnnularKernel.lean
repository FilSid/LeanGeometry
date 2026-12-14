module

public import LeanGeometry.Ilmanen1995.ProperLocalCurvatureEstimate
import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeInward
import all LeanGeometry.Ilmanen1995.RegularComplementaryCut
import all LeanGeometry.Ilmanen1995.SharpMaterialRadialAbsorption
import Mathlib.Tactic.Linarith

/-! # Regular cuts and the weighted estimate for the cylinder inequality

The full inner-ball coefficient requires absorption only on the transition
annulus. We use the cut identity and coarea before any global Young estimate.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold unitInterval InnerProductSpace

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J°" => Ioo (0 : ℝ) 1

set_option maxHeartbeats 1300000 in
/-- Gauss–Bonnet and Fenchel on almost every regular ball, with the
material exterior coarea measure and the original component correction.
The cutoff and absorption can be chosen after this geometric step. -/
public theorem RadialCoareaKernel.ae_regularBall_curvature_upper_bound
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    {n : ℕ∞ω} (hn : n ≠ 0) [IsManifold IP n M] {R : ℝ}
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x-y‖ ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)) :
    ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in S.position ⁻¹' Metric.closedBall y u, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.closedBall y u, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          (8 * Real.pi * ((G : ℝ) / 2) -
            8 * Real.pi * ((ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard : ℝ)) +
          4 * ∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice u := by
  classical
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

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {y : E}

set_option maxHeartbeats 700000 in
/-- The common pre-absorption estimate and finiteness facts on an actual
proper slice. Properness gives finite area on the full open ball. No
uniform area ratio is needed to integrate the regular cuts. -/
public theorem RadialCoareaKernel.weighted_curvatureEstimate
    (K : S.RadialCoareaKernel y 1) {R B : ℝ} (hR : 1 < R)
    (hCut : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in S.position ⁻¹' Metric.closedBall y u, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.closedBall y u, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          B +
            4 * ∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice u) :
    let ρ (x : M) := ‖S.position x-y‖
    let a (x : M) := Real.sqrt (S.secondFundamentalSq x)
    let U := ρ ⁻¹' Iio R
    S.area U ≠ (⊤ : ℝ≥0∞) ∧
    IntegrableOn (fun x ↦ (a x)^2) U S.area ∧
    IntegrableOn (fun x ↦ ‖S.meanCurvature x‖^2) U S.area ∧
    (∫ x in U, radialCutoff R (ρ x) * (a x)^2 ∂S.area) ≤
      (∫ x in U, radialCutoff R (ρ x) * ‖S.meanCurvature x‖^2 ∂S.area) + B +
        ∫ x in ρ ⁻¹' Ioo 1 R,
          4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹) ∂S.area := by
  let ρ (x : M) := ‖S.position x-y‖
  let κ := S.radialCurvatureMajorant y K.gradient
  let a (x : M) := Real.sqrt (S.secondFundamentalSq x)
  let g := K.exteriorJacobian
  have hρ : Measurable ρ := (S.proper.continuous.sub continuous_const).norm.measurable
  have ha : Measurable a := S.continuous_secondFundamentalSq.sqrt.measurable
  have hκ := S.measurable_radialCurvatureMajorant y K.continuous_gradient
  have hg : Measurable g := K.measurable_exteriorJacobian
  have haSq (x : M) : (a x)^2 = S.secondFundamentalSq x := Real.sq_sqrt (S.secondFundamentalSq_nonneg x)
  have hRhoBall (r : ℝ) : ρ ⁻¹' Iio r = S.position ⁻¹' Metric.ball y r := by
    ext x
    simp [ρ,Metric.mem_ball,dist_eq_norm]
  have hRhoClosed (r : ℝ) : {x | ρ x ≤ r} = S.position ⁻¹' Metric.closedBall y r := by
    ext x
    simp [ρ,Metric.mem_closedBall,dist_eq_norm]
  have hA := S.integrableOn_ball y S.continuous_secondFundamentalSq R
  rw [← hRhoBall] at hA
  have hA' : IntegrableOn (fun x ↦ (a x)^2) (ρ ⁻¹' Iio R) S.area := by simpa only [haSq] using hA
  have hH := S.integrableOn_ball y (S.continuous_meanCurvature.norm.pow 2) R
  rw [← hRhoBall] at hH
  have hMass : S.area (ρ ⁻¹' Iio R) ≠ (⊤ : ℝ≥0∞) := by
    let _ := S.area_compact_finite
    rw [hRhoBall]
    exact measure_ne_top_of_subset (preimage_mono Metric.ball_subset_closedBall)
      (S.proper.isCompact_preimage (isCompact_closedBall y R)).measure_ne_top
  have hFb : ∀ᵐ u ∂volume, ∀ᵐ x ∂K.exteriorSlice u, ρ x ∈ Ioo 1 R →
      ENNReal.ofReal (κ x) * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹) :=
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun x hx ↦ by
      have hj : g x = ENNReal.ofReal ‖K.gradient x‖ :=
        indicator_of_mem (show x ∈ ρ ⁻¹' Ioi 1 from hx.1) _
      rw [hj]
      exact S.ofReal_radialCurvatureMajorant_mul_gradient_le y K.gradient x
  have hCut' : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in {x | ρ x ≤ u}, (a x)^2 ∂S.area) ≤
        (∫ x in {x | ρ x ≤ u}, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          B + 4 * ∫ x, κ x ∂K.exteriorSlice u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hCut] with u hu hCutU
    rw [hRhoClosed]
    simpa only [haSq] using hCutU
  have hW := integral_weighted_curvature_le_of_regular_cuts
    S.area K.exteriorSlice ρ a (fun x ↦ ‖S.meanCurvature x‖) κ hρ ha hκ
    (fun x ↦ Real.sqrt_nonneg _) (S.radialCurvatureMajorant_nonneg y K.gradient) g hg
    hR hMass hA' hH K.exteriorSlice_support K.exteriorSlice_coarea hFb
    (K.ae_integrable_radialCurvatureMajorant (R := R)) hCut'
  exact ⟨hMass, hA', hH, hW⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
