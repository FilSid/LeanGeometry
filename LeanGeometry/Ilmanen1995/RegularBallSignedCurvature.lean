module

public import LeanGeometry.Ilmanen1995.SignedRadialBoundaryCurvature
public import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone
public import LeanGeometry.Ilmanen1995.MaterialTranslation
import all LeanGeometry.Ilmanen1995.SignedRadialBoundaryCurvature
import all LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # A signed estimate on the native sphere arcs with the coarea gradient -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)

omit [FiniteDimensional ℝ E] in
private theorem exterior_gradient_chart {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source)
    (hr : 1 < ‖S.position x-y‖) :
    let X := S.position ∘ S.inverse i
    let z := S.charts i x
    K.gradient x = Huisken1990.chartGradient X std (fun w ↦ ‖X w-y‖) z := by
  intro X z
  have hz := (S.charts i).map_source hx
  have hi : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  have he := K.chart_gradient_one i z hz
  rw [hi] at he
  have hc : ContinuousAt X z := (S.smooth i).continuousOn.continuousAt ((S.charts i).open_target.mem_nhds hz)
  have h1 : 1 < ‖X z-y‖ := by dsimp only [X,comp_apply]; rwa [hi]
  have hnear : (fun w ↦ smoothAnnularRadius (X w-y)) =ᶠ[𝓝 z] fun w ↦ ‖X w-y‖ :=
    ((hc.sub continuousAt_const).norm.eventually (Ioi_mem_nhds h1)).mono
      fun w hw ↦ smoothAnnularRadius_eq_norm _ (show 1 ≤ ‖X w-y‖ from hw.le)
  rw [he]
  change Huisken1990.chartGradient X std (fun w ↦ smoothAnnularRadius (X w-y)) z = _
  simp only [Huisken1990.chartGradient,hnear.fderiv_eq (𝕜 := ℝ)]

private theorem exterior_gradient_projection {x : M} (hr : 1 < ‖S.position x-y‖) :
    K.gradient x = (S.tangentPlane x).val (‖S.position x-y‖⁻¹ • (S.position x-y)) := by
  obtain ⟨i,hx⟩ := S.cover x
  let X := S.position ∘ S.inverse i
  let z := S.charts i x
  let Y := fun w ↦ X w-y
  have hz := (S.charts i).map_source hx
  have hi : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  have hv : Y z = S.position x-y := by dsimp only [Y,X,comp_apply]; rw [hi]
  have hY : DifferentiableAt ℝ Y z :=
    ((S.smooth i).differentiableOn (by decide)).differentiableAt
      ((S.charts i).open_target.mem_nhds hz) |>.sub_const y
  have hImm : Injective (fderiv ℝ Y z) := by
    unfold Y
    rw [fderiv_sub_const]
    exact native_chart_immersion S i hz
  have h := chartGradient_norm_eq_starProjection std hY
    (show Y z ≠ 0 from norm_pos_iff.mp (hv.symm ▸ zero_lt_one.trans hr)) hImm
  dsimp only at h
  rw [hv] at h
  rw [exterior_gradient_chart K hx hr,S.tangentPlane_val_eq_chart_range_starProjection hx]
  simpa only [Y,X,z,Huisken1990.chartGradient,fderiv_sub_const] using h
variable {A : Type*} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

private theorem signed_edge_lower (a : C.Triangle × Fin 3)
    (hr : 1 < r) (hEdge : MapsTo (C.materialEdge a) J° (S.position ⁻¹' Metric.sphere y r))
    {t : ℝ} (ht : t ∈ J°) :
    let x := C.materialEdge a t
    let c := curveCurvatureVector (S.position ∘ C.materialEdge a) t
    let g := K.gradient x
    ‖g‖ / r ≤ ⟪c,-‖g‖⁻¹ • g⟫_ℝ + Real.sqrt (S.secondFundamentalSq x) / ‖g‖ := by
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
  exact signed_curvature_lower (zero_lt_one.trans hr) hh.1 hh.2

private noncomputable def radialError (K : S.RadialCoareaKernel y 1) (x : M) :=
  Real.sqrt (S.secondFundamentalSq x) / ‖K.gradient x‖

variable [BorelSpace M]

private theorem measurable_radialError : Measurable (radialError K) :=
  S.continuous_secondFundamentalSq.sqrt.measurable.div K.continuous_gradient.norm.measurable

private theorem signed_edge_lower_ae (hr : 1 < r) {B : Type*} [Countable B]
    (side : B → C.Triangle × Fin 3)
    (hEdge : ∀ e, MapsTo (C.materialEdge (side e)) J° (S.position ⁻¹' Metric.sphere y r))
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      let x := C.materialEdge (side e) t
      let g := K.gradient x
      kg x = ⟪curveCurvatureVector (S.position ∘ C.materialEdge (side e)) t,-‖g‖⁻¹ • g⟫_ℝ) :
    ∀ᵐ x ∂C.nativeBoundaryArclength side, ‖K.gradient x‖ / r ≤ kg x + radialError K x := by
  rw [IndexedRegularBallCut.nativeBoundaryArclength, Measure.ae_sum_iff]
  intro e
  let c := C.materialEdge (side e)
  have hMeas : Measurable c := (S.inverseMeasurable _).comp
    ((((C.pieces (side e).1.1).smooth (side e).1.2).continuous.comp
      (contDiff_coordinateTriangleEdge _).continuous).measurable)
  apply (ae_map_iff hMeas.aemeasurable
    (measurableSet_le (K.continuous_gradient.norm.measurable.div_const r)
      (hkg.add (measurable_radialError K)))).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [show c t = C.materialEdge (side e) t from rfl, Pi.add_apply, hRead e t ht]
  exact signed_edge_lower K C _ hr (hEdge e) ht

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
