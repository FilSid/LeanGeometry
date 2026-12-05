module

public import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeArclength
public import LeanGeometry.Ilmanen1995.OpenBoundaryCurvatureIntegral
import LeanGeometry.Ilmanen1995.NonlinearBoundaryPeriod
import all LeanGeometry.Ilmanen1995.PositiveMovingFrame
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The signed curvature integral of the actual sphere edges -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal unitInterval InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem continuousOn_chartGramSchmidtFrame_of_C2 {X : Plane → E} {U : Set Plane}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hImm : ∀ z ∈ U, Injective (fderiv ℝ X z)) (i : Fin 2) :
    ContinuousOn (chartGramSchmidtFrame X i) U := by
  have hD := hX.continuousOn_fderiv_of_isOpen hU (by decide)
  have hA := hD.clm_apply (continuousOn_const (c := ((1,0) : Plane)))
  have hB := hD.clm_apply (continuousOn_const (c := ((0,1) : Plane)))
  have hCoeff : ContinuousOn (chartFrameProjectionCoeff X) U :=
    (hA.inner (𝕜 := ℝ) hB).div (hA.norm.pow 2) fun z hz ↦
      pow_ne_zero _ (norm_ne_zero_iff.mpr (chartFrame_axis_image_ne_zero (hImm z hz)))
  have hQ : ContinuousOn (chartFrameComplement X) U :=
    continuousOn_const.sub (hCoeff.smul continuousOn_const)
  fin_cases i
  · change ContinuousOn (fun z ↦ ‖fderiv ℝ X z (1,0)‖⁻¹ • ((1,0) : Plane)) U
    exact (hA.norm.inv₀ (fun z hz ↦ norm_ne_zero_iff.mpr
      (chartFrame_axis_image_ne_zero (hImm z hz)))).smul continuousOn_const
  · change ContinuousOn (fun z ↦ ‖fderiv ℝ X z (chartFrameComplement X z)‖⁻¹ •
      chartFrameComplement X z) U
    exact ((hD.clm_apply hQ).norm.inv₀ (fun z hz ↦ norm_ne_zero_iff.mpr
      (chartFrame_complement_image_ne_zero (hImm z hz)))).smul hQ

/-- The sphere edge density of the reference inward conormal is
integrable on the closed edge of a local immersed triangle. First
derivative rank is needed only along the closed triangle. -/
public theorem intervalIntegrable_planarImmersionPath_signedEdgeDensity
    {X : Plane → E} {V : Set Plane} (hV : IsOpen V) (hTriangle : standardCoordinateTriangle ⊆ V)
    (hX : ContDiffOn ℝ 2 X V)
    (hImm : ∀ z ∈ standardCoordinateTriangle, Injective (fderiv ℝ X z)) (j : Fin 3) :
    IntervalIntegrable
      (signedGeodesicEdgeDensity (X ∘ coordinateTriangleEdge j)
        (planarImmersionPathConormal X (coordinateTriangleEdge j))) volume 0 1 := by
  let Q := V ∩ (fderiv ℝ X) ⁻¹' {L : Plane →L[ℝ] E | Injective L}
  have hQ : IsOpen Q := (hX.continuousOn_fderiv_of_isOpen hV (by decide)).isOpen_inter_preimage
    hV ContinuousLinearMap.isOpen_injective
  have hXQ : ContDiffOn ℝ 2 X Q := hX.mono inter_subset_left
  let p := coordinateTriangleEdge j
  have hp : ContDiff ℝ 2 p := by
    dsimp only [p]
    fin_cases j
    · change ContDiff ℝ 2 (fun t : ℝ ↦ (t,(0 : ℝ)))
      fun_prop
    · change ContDiff ℝ 2 (fun t : ℝ ↦ (1-t,t))
      fun_prop
    · change ContDiff ℝ 2 (fun t : ℝ ↦ ((0 : ℝ),1-t))
      fun_prop
  let U := p ⁻¹' Q
  have hU : IsOpen U := hQ.preimage hp.continuous
  have hJ : uIcc (0 : ℝ) 1 ⊆ U := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ ⟨hTriangle (coordinateTriangleEdge_mem j ht),hImm _ (coordinateTriangleEdge_mem j ht)⟩
  have hVel (t : ℝ) (ht : t ∈ U) : deriv (X ∘ p) t ≠ 0 := by
    have hD := (hXQ.differentiableOn (by decide)).differentiableAt (hQ.mem_nhds ht)
    rw [hD.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordinateTriangleEdge j t) |>.deriv]
    intro hz
    have hInj : Injective (fderiv ℝ X (p t)) := ht.2
    have he := hInj (hz.trans (map_zero _).symm)
    fin_cases j <;> simp [coordinateTriangleEdgeVelocity] at he
  have hγ : ContDiffOn ℝ 2 (X ∘ p) U := hXQ.comp hp.contDiffOn (mapsTo_preimage _ _)
  have hnFrame (i : Fin 2) : ContinuousOn
      ((fun z ↦ fderiv ℝ X z (chartGramSchmidtFrame X i z)) ∘ p) U :=
    ((hXQ.continuousOn_fderiv_of_isOpen hQ (by decide)).clm_apply
      (continuousOn_chartGramSchmidtFrame_of_C2 hQ hXQ (fun _ hz ↦ hz.2) i)).comp
        hp.continuous.continuousOn (mapsTo_preimage _ _)
  have hN : ContinuousOn (planarImmersionPathConormal X p) U :=
    continuousOn_orientedEdgeConormal_of_regular hU hγ hVel (hnFrame 0) (hnFrame 1)
  exact intervalIntegrable_signedGeodesicEdgeDensity_of_regular hU hJ hγ hVel (hN.mono hJ)

namespace ProperImmersedSurfaceSlice

variable {M A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [BorelSpace M] in
/-- The signed density in the native atlas Gauss–Bonnet theorem is
integrable along every actual mesh side. -/
public theorem IndexedRegularBallCut.intervalIntegrable_materialEdge_signedDensity
    (a : C.Triangle × Fin 3) :
    IntervalIntegrable
      (signedGeodesicEdgeDensity (S.position ∘ C.materialEdge a)
        (planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2)))
      volume 0 1 := by
  let i := a.1
  let q := C.coordinates i
  let idx := C.idx i.1
  let W := q ⁻¹' (S.charts idx).target
  let X := S.position ∘ C.materialFace i
  have hq : ContDiff ℝ 2 q := (C.pieces i.1).smooth i.2
  have hW : IsOpen W := (S.charts idx).open_target.preimage hq.continuous
  have hΔ : standardCoordinateTriangle ⊆ W := C.in_target i.1 i.2
  have hX : ContDiffOn ℝ 2 X W :=
    (S.smooth idx).comp hq.contDiffOn (mapsTo_preimage _ _)
  have hRank (z : Plane) (hz : z ∈ standardCoordinateTriangle) : Injective (fderiv ℝ X z) := by
    have hqD := hq.differentiable (by decide) z
    have hQ := hΔ hz
    have hSD := (S.smooth idx).differentiableOn (by decide) (q z) hQ
    have hSAt := hSD.differentiableAt ((S.charts idx).open_target.mem_nhds hQ)
    change Injective (fderiv ℝ ((S.position ∘ S.inverse idx) ∘ q) z)
    rw [fderiv_comp z hSAt hqD]
    have hSInj : Injective (fderiv ℝ (S.position ∘ S.inverse idx) (q z)) := by
      let b := Module.Basis.finTwoProd ℝ
      have hb : (b : Fin 2 → Plane) = ![(1,0),(0,1)] := by
        funext j
        fin_cases j <;> simp [b]
      apply LinearMap.injective_of_linearIndependent
        (f := (fderiv ℝ (S.position ∘ S.inverse idx) (q z)).toLinearMap) (by rw [b.span_eq])
      rw [hb]
      exact S.frameIndependent idx (q z) hQ
    exact hSInj.comp ((C.pieces i.1).rank i.2 z hz)
  exact intervalIntegrable_planarImmersionPath_signedEdgeDensity hW hΔ hX hRank a.2

omit [BorelSpace M] in
/-- For the unpaired boundary labels, the exact density in native
Gauss–Bonnet equals the induced slice integral of a pointwise signed
curvature readout. The arclength equality is supplied by
`sphereSlice_eq_sum_materialEdge_arclength` on the same labels. -/
public theorem IndexedRegularBallCut.integral_unpairedEdge_density_eq_slice
    [CompleteSpace E] {EB : Type*} [Fintype EB] (side : EB → C.Triangle × Fin 3)
    (slice : Measure M)
    (hArc : slice = Measure.sum fun e ↦ ((volume.restrict J°).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (S.position ∘ C.materialEdge (side e)) s‖)).map
        (C.materialEdge (side e)))
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° → kg (C.materialEdge (side e) t) =
      geodesicCurvature (S.position ∘ C.materialEdge (side e))
        (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
          (coordinateTriangleEdge (side e).2)) t) :
    Integrable kg slice ∧
      (∑ e, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (S.position ∘ C.materialEdge (side e))
        (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
          (coordinateTriangleEdge (side e).2)) t) = ∫ x, kg x ∂slice := by
  let n (e : EB) := planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
    (coordinateTriangleEdge (side e).2)
  have hMeas (e : EB) : Measurable (C.materialEdge (side e)) :=
    (S.inverseMeasurable _).comp
      ((((C.pieces (side e).1.1).smooth (side e).1.2).continuous.comp
        (contDiff_coordinateTriangleEdge _).continuous).measurable)
  exact integral_geodesicCurvature_eq_sum_open_edge_density slice S.position
    (fun e ↦ C.materialEdge (side e)) (fun _ ↦ 0) (fun _ ↦ 1) hMeas (fun _ ↦ zero_le_one) hArc
    n kg hkg hRead (fun e ↦ C.intervalIntegrable_materialEdge_signedDensity (side e))

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
