module

public import LeanGeometry.Ilmanen1995.MaterialRadialCurvatureMajorant
public import LeanGeometry.Ilmanen1995.ProperRadialCoareaKernel
public import LeanGeometry.Ilmanen1995.RegularBallNativeSphereMeasure
import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeInward
import all LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation
import LeanGeometry.Ilmanen1995.MaterialTranslation
import Mathlib.Tactic.FinCases

/-! # Boundary curvature domination on the native mesh of each material cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E}

omit [FiniteDimensional ℝ E] in
/-- With reference scale one, the coarea gradient uses the smooth radius
of the original translated position and its original induced metric. -/
public theorem RadialCoareaKernel.chart_gradient_one (K : S.RadialCoareaKernel y 1)
    (j : ℕ) (z : Plane) (hz : z ∈ (S.charts j).target) :
    K.gradient (S.inverse j z) =
      Huisken1990.chartGradient (S.position ∘ S.inverse j) std
        (fun w ↦ smoothAnnularRadius (S.position (S.inverse j w)-y)) z := by
  have hFrame : (![(1,0),(0,1)] : Fin 2 → Plane) = ⇑std := by
    funext i
    fin_cases i <;> simp
  have h := K.chart_gradient j z hz
  have hX : S.radialNormalizedPosition y 1 ∘ S.inverse j =
      fun w ↦ (S.position ∘ S.inverse j) w-y := by
    funext w
    simp [radialNormalizedPosition]
  have hf : S.radialSmoothCoordinate y 1 ∘ S.inverse j =
      fun w ↦ smoothAnnularRadius (S.position (S.inverse j w)-y) := by
    funext w
    simp [radialSmoothCoordinate,radialNormalizedPosition]
  rw [hX,hf,hFrame] at h
  rw [h]
  simp only [Huisken1990.chartGradient,fderiv_sub_const]

variable {A : Type*} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

set_option maxHeartbeats 450000 in
/-- The actual ambient edge curvature of a native spherical side obeys
(13) against the very gradient in the radial coarea kernel. -/
public theorem IndexedRegularBallCut.norm_curveCurvatureVector_materialEdge_le_majorant
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r) (a : C.Triangle × Fin 3)
    (hEdge : MapsTo (C.materialEdge a) J° (S.position ⁻¹' Metric.sphere y r))
    {t : ℝ} (ht : t ∈ J°) :
    ‖curveCurvatureVector (S.position ∘ C.materialEdge a) t‖ ≤
      S.radialCurvatureMajorant y K.gradient (C.materialEdge a t) := by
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
  have hReg : fderiv ℝ (fun w ↦ ‖S.position (S.inverse j w)-y‖ ^ 2) (S.charts j x) ≠ 0 := by
    have hScore : D.score none x = 0 := by rw [D.boundary_score,hRad,sub_self]
    have h := D.regular j x hx none hScore
    have hFn : D.score none ∘ S.inverse j = fun w ↦ ‖S.position (S.inverse j w)-y‖ ^ 2-r^2 :=
      funext fun w ↦ D.boundary_score (S.inverse j w)
    rwa [hFn,fderiv_sub_const] at h
  have hq : ContDiff ℝ 2 q := (C.pieces a.1.1).smooth a.1.2
  have hp : ContDiff ℝ 2 p := by
    change ContDiff ℝ 2 (coordinateTriangleEdge a.2)
    generalize a.2 = i
    fin_cases i
    · change ContDiff ℝ 2 (fun t : ℝ ↦ (t,(0 : ℝ)))
      fun_prop
    · change ContDiff ℝ 2 (fun t : ℝ ↦ (1-t,t))
      fun_prop
    · change ContDiff ℝ 2 (fun t : ℝ ↦ ((0 : ℝ),1-t))
      fun_prop
  have hψ : ContDiffAt ℝ 2 ψ t := (hq.comp hp).contDiffAt
  have hF : DifferentiableAt ℝ X (ψ t) :=
    ((S.smooth j).differentiableOn (by decide)).differentiableAt ((S.charts j).open_target.mem_nhds hz)
  have hSpeed : deriv (S.position ∘ C.materialEdge a) t ≠ 0 := by
    change deriv (X ∘ ψ) t ≠ 0
    have hD := ((hq.differentiable (by decide) (p t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coordinateTriangleEdge a.2 t)).deriv
    change deriv ψ t = _ at hD
    rw [(hF.hasFDerivAt.comp_hasDerivAt t (hψ.differentiableAt (by decide)).hasDerivAt).deriv, hD]
    intro h
    have h0 := (native_chart_immersion S j hz) (h.trans (map_zero _).symm)
    have hV := (C.pieces a.1.1).rank a.1.2 (p t) hw (h0.trans (map_zero _).symm)
    generalize ha : a.2 = i at hV
    fin_cases i <;> simp [coordinateTriangleEdgeVelocity] at hV
  have hPath : (fun u ↦ S.position (S.inverse j (ψ u))) =ᶠ[𝓝 t] (S.position ∘ C.materialEdge a) :=
    Filter.EventuallyEq.rfl
  have hSphere : ∀ᶠ u in 𝓝 t, ‖(S.position ∘ C.materialEdge a) u-y‖ = ‖S.position x-y‖ :=
    (isOpen_Ioo.eventually_mem ht).mono fun u hu ↦
      ((dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (hEdge hu))).trans hRad.symm
  exact S.norm_curveCurvatureVector_le_radialCurvatureMajorant y K.gradient K.chart_gradient_one hx
    (hRad.symm ▸ hr) hReg hψ hAt hPath hSphere hSpeed

/-- Signed native geodesic curvature is at most the majorant at each point
of an open spherical side. The sign is the actual inward conormal. -/
public theorem IndexedRegularBallCut.geodesicCurvature_materialEdge_le_majorant
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r) (a : C.Triangle × Fin 3)
    (hEdge : MapsTo (C.materialEdge a) J° (S.position ⁻¹' Metric.sphere y r))
    {t : ℝ} (ht : t ∈ J°) :
    geodesicCurvature (S.position ∘ C.materialEdge a)
      (planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2)) t ≤
        S.radialCurvatureMajorant y K.gradient (C.materialEdge a t) := by
  let n := planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2) t
  have hn : ‖n‖ ≤ 1 := by
    have h := C.sphereEdge_conormal_eq_inward_radial (zero_lt_one.trans hr) a hEdge ht
    dsimp only at h
    change n = _ at h
    rw [h,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hAux (s : ℝ) (hs : 0 ≤ s) : s⁻¹ * s ≤ 1 := by
      rcases eq_or_lt_of_le hs with h0 | hpos
      · simp [← h0]
      · rw [inv_mul_cancel₀ hpos.ne']
    exact hAux _ (norm_nonneg _)
  have hh := C.norm_curveCurvatureVector_materialEdge_le_majorant K hr a hEdge ht
  unfold geodesicCurvature
  exact (real_inner_le_norm _ n).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hh)

variable [BorelSpace M]

/-- The native arclength measure transports the pointwise domination to
its almost-everywhere statement on the same material boundary. -/
public theorem IndexedRegularBallCut.ae_geodesicCurvature_le_majorant_nativeBoundaryArclength
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r) {EB : Type*} [Countable EB]
    (side : EB → C.Triangle × Fin 3)
    (hLevel : ∀ e, MapsTo (C.materialEdge (side e)) J° (S.position ⁻¹' Metric.sphere y r))
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      kg (C.materialEdge (side e) t) =
        geodesicCurvature (S.position ∘ C.materialEdge (side e))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
            (coordinateTriangleEdge (side e).2)) t) :
    ∀ᵐ x ∂C.nativeBoundaryArclength side, kg x ≤ S.radialCurvatureMajorant y K.gradient x := by
  rw [IndexedRegularBallCut.nativeBoundaryArclength, Measure.ae_sum_iff]
  intro e
  let c := C.materialEdge (side e)
  have hMeas : Measurable c := (S.inverseMeasurable _).comp
    ((((C.pieces (side e).1.1).smooth (side e).1.2).continuous.comp
      (contDiff_coordinateTriangleEdge _).continuous).measurable)
  apply (ae_map_iff hMeas.aemeasurable
    (measurableSet_le hkg (S.measurable_radialCurvatureMajorant y K.continuous_gradient))).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [show c t = C.materialEdge (side e) t from rfl, hRead e t ht]
  exact C.geodesicCurvature_materialEdge_le_majorant K hr _ (hLevel e) ht

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
