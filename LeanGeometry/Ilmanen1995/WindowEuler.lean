module

public import LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.SignedRadialBoundaryCurvature
import all LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation
import Mathlib.Tactic.FinCases
public import LeanGeometry.Ilmanen1995.NativeSphereFenchelMajorant
public import LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
public import LeanGeometry.Ilmanen1995.RegularBallExteriorCurvatureIdentity
public import LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.CompactOpenCurvatureEnergy
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import Mathlib.Tactic.Linarith

/-! # Comparing the full Fenchel majorant to signed geodesic curvature

Retaining the reciprocal gradient instead of weakening it to the gradient
lets this estimate treat sheets missing the center of a regular cut. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (K : S.RadialCoareaKernel y 1)


local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r

variable {A : Type*}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

private theorem edge_majorant_le_signed (a : C.Triangle × Fin 3)
    (hr : 1 < r) (hEdge : MapsTo (C.materialEdge a) J° (S.position ⁻¹' Metric.sphere y r))
    {t : ℝ} (ht : t ∈ J°) :
    let x := C.materialEdge a t
    let c := curveCurvatureVector (S.position ∘ C.materialEdge a) t
    let g := K.gradient x
    S.radialCurvatureMajorant y K.gradient x ≤ ⟪c,-‖g‖⁻¹ • g⟫_ℝ + 2 * (Real.sqrt (S.secondFundamentalSq x) / ‖g‖) := by
  let j := C.idx a.1.1
  let p := coordinateTriangleEdge a.2
  let q := C.coordinates a.1
  let ψ := q ∘ p
  let x := C.materialEdge a t
  let X := S.position ∘ S.inverse j
  have hw := coordinateTriangleEdge_mem a.2 (Ioo_subset_Icc_self ht)
  have hz : ψ t ∈ (S.charts j).target := C.in_target _ _ hw
  have hxEq : x = (S.charts j).symm (ψ t) := S.inverse_eq j hz
  have hx : x ∈ (S.charts j).source := hxEq.symm ▸ (S.charts j).map_target hz
  have hAt : ψ t = S.charts j x := by rw [hxEq,(S.charts j).right_inv hz]
  have hRad : ‖S.position x-y‖ = r :=
    (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (hEdge ht))
  have hq : ContDiff ℝ 2 q := (C.pieces a.1.1).smooth a.1.2
  have hp : ContDiff ℝ 2 p := by
    change ContDiff ℝ 2 (coordinateTriangleEdge a.2)
    generalize a.2 = l
    fin_cases l
    · exact contDiff_id.prodMk contDiff_const
    · exact (contDiff_const.sub contDiff_id).prodMk contDiff_id
    · exact contDiff_const.prodMk (contDiff_const.sub contDiff_id)
  have hψ : ContDiffAt ℝ 2 ψ t := (hq.comp hp).contDiffAt
  have hSpeed : deriv (S.position ∘ C.materialEdge a) t ≠ 0 :=
    (native_face_edge_smooth_regular S j a.2 (q := q) (C.in_target _ _)
      (fun _ _ ↦ hq.contDiffAt) ((C.pieces a.1.1).rank a.1.2) (Ioo_subset_Icc_self ht)).2
  let Y := fun z ↦ X z-y
  have hY : ContDiffAt ℝ 2 Y (ψ t) :=
    ((S.smooth j).sub contDiffOn_const).contDiffAt ((S.charts j).open_target.mem_nhds hz)
  have hImm : Injective (fderiv ℝ Y (ψ t)) := by
    unfold Y
    rw [fderiv_sub_const]
    exact native_chart_immersion S j hz
  have hYt : ‖Y (ψ t)‖ = r := hRad
  have hSpeed' : deriv (Y ∘ ψ) t ≠ 0 := by
    change deriv (fun t ↦ (S.position ∘ C.materialEdge a) t-y) t ≠ 0
    rwa [deriv_sub_const]
  have hSphere : ∀ᶠ u in 𝓝 t, ‖(Y ∘ ψ) u‖ = ‖Y (ψ t)‖ :=
    (isOpen_Ioo.eventually_mem ht).mono fun u hu ↦
      ((dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (hEdge hu))).trans hRad.symm
  have hh := radial_signed_curvature_error hY hψ
    (norm_pos_iff.mp (hYt.symm ▸ zero_lt_one.trans hr)) hImm hSphere hSpeed'
  have hGrad : Huisken1990.chartGradient Y std (fun w ↦ ‖Y w‖) (ψ t) = K.gradient x := by
    rw [hAt,exterior_gradient_chart K hx (hRad.symm ▸ hr)]
    simp only [Y,X,Huisken1990.chartGradient,fderiv_sub_const]
  have hA : chartSecondFundamentalSq Y std (ψ t) = S.secondFundamentalSq x := by
    rw [hAt,S.secondFundamentalSq_eq_chart hx]
    exact chartSecondFundamentalSq_sub_const _ _ _ _
  have hC : curveCurvatureVector (Y ∘ ψ) t = curveCurvatureVector (S.position ∘ C.materialEdge a) t :=
    curveCurvatureVector_sub_const _ _ _
  dsimp only at hh
  rw [hYt,hGrad,hA,hC] at hh
  change (Real.sqrt (S.secondFundamentalSq x) + ‖S.position x-y‖⁻¹) / ‖K.gradient x‖ ≤ _
  rw [hRad, real_inner_smul_right, neg_mul, inv_mul_eq_div, ← neg_div,
    ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [(le_abs_self _).trans hh.2]) (norm_nonneg _)

variable [BorelSpace M]

private theorem edge_majorant_le_signed_ae (hr : 1 < r) {B : Type*} [Countable B]
    (side : B → C.Triangle × Fin 3)
    (hEdge : ∀ e, MapsTo (C.materialEdge (side e)) J° (S.position ⁻¹' Metric.sphere y r))
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      let x := C.materialEdge (side e) t
      let g := K.gradient x
      kg x = ⟪curveCurvatureVector (S.position ∘ C.materialEdge (side e)) t,-‖g‖⁻¹ • g⟫_ℝ) :
    ∀ᵐ x ∂C.nativeBoundaryArclength side, S.radialCurvatureMajorant y K.gradient x ≤ kg x + 2 * radialError K x := by
  rw [IndexedRegularBallCut.nativeBoundaryArclength, Measure.ae_sum_iff]
  intro e
  let c := C.materialEdge (side e)
  have hMeas : Measurable c := (S.inverseMeasurable _).comp
    ((((C.pieces (side e).1.1).smooth (side e).1.2).continuous.comp
      (contDiff_coordinateTriangleEdge _).continuous).measurable)
  apply (ae_map_iff hMeas.aemeasurable
    (measurableSet_le (S.measurable_radialCurvatureMajorant y K.continuous_gradient)
      (hkg.add (measurable_const.mul (measurable_radialError K))))).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [show c t = C.materialEdge (side e) t from rfl, Pi.add_apply, hRead e t ht]
  exact edge_majorant_le_signed K C _ hr (hEdge e) ht

variable [T2Space M] [SecondCountableTopology M] [Nonempty M]

set_option maxHeartbeats 760000 in
public theorem integral_majorant_le_euler (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hκ : Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r))
    (hErr : Integrable (fun x ↦ Real.sqrt (S.secondFundamentalSq x) / ‖K.gradient x‖)
      (K.exteriorSlice r)) :
    (∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice r) ≤
      2 * Real.pi * (materialEulerCharacteristic ↥(cut) : ℝ) +
      (∫ x in (cut), S.secondFundamentalSq x ∂S.area) / 2 +
      2 * ∫ x, Real.sqrt (S.secondFundamentalSq x) / ‖K.gradient x‖ ∂K.exteriorSlice r := by
  obtain ⟨D,F,A,k,path,d,C,EI,EB,mesh,kg,hkg,hInt,hCover,hRead,hEq⟩ :=
    S.exists_regularBall_curvatureIdentity y (zero_lt_one.trans hr) hReg hSmooth
  let _ := mesh.finiteBoundarySide C
  let side : EB → C.Triangle × Fin 3 := fun e ↦ mesh.sides.symm (.inr e)
  have hEdge (e : EB) : MapsTo (C.materialEdge (side e)) J° (sph) := by
    intro t ht
    have ht' : C.materialEdge (side e) t ∈ ⋃ e : EB, C.materialEdge (side e) '' J° :=
      mem_iUnion.mpr ⟨e,mem_image_of_mem (C.materialEdge (side e)) ht⟩
    exact (hCover ▸ ht').1
  have hRead' (e : EB) (t : ℝ) (ht : t ∈ J°) :
      let x := C.materialEdge (side e) t
      let g := K.gradient x
      kg x = ⟪curveCurvatureVector (S.position ∘ C.materialEdge (side e)) t,-‖g‖⁻¹ • g⟫_ℝ := by
    let a := side e
    let j := C.idx a.1.1
    let z := C.coordinates a.1 (coordinateTriangleEdge a.2 t)
    let x := C.materialEdge a t
    have hz : z ∈ (S.charts j).target :=
      C.in_target _ _ (coordinateTriangleEdge_mem _ (Ioo_subset_Icc_self ht))
    have hxEq : x = (S.charts j).symm z := S.inverse_eq j hz
    have hx : x ∈ (S.charts j).source := hxEq.symm ▸ (S.charts j).map_target hz
    have hAt : S.charts j x = z := by rw [hxEq,(S.charts j).right_inv hz]
    have hRad : ‖S.position x-y‖ = r :=
      (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (hEdge e ht))
    have hg := exterior_gradient_chart K hx (hRad.symm ▸ hr)
    dsimp only at hg
    rw [hAt] at hg
    change kg x = ⟪_, -‖K.gradient x‖⁻¹ • K.gradient x⟫_ℝ
    rw [hg]
    exact hRead e t ht
  have hDom := edge_majorant_le_signed_ae K C hr side hEdge kg hkg hRead'
  have hArc := C.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover K hr hFull mesh hCover
  change C.nativeBoundaryArclength side = K.exteriorSlice r at hArc
  rw [hArc] at hDom hInt hEq
  simp only [setIntegral_congr_set C.openBall_ae_eq_closedBall] at hEq
  have hh := integral_mono_ae hκ (hInt.add (hErr.const_mul 2)) hDom
  rw [integral_add' hInt (hErr.const_mul 2), integral_const_mul] at hh
  have hp : 0 ≤ ∫ x in (cut), ‖S.meanCurvature x‖^2 ∂S.area :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith only [hh,hEq,hp]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
