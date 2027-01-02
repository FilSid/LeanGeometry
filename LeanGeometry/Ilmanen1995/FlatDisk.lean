module

public import LeanGeometry.Ilmanen1995.FlatPlaneFlow
public import LeanGeometry.Ilmanen1995.AnnularLocalCurvatureEstimate
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # A flat disk with its induced metric and native area

Ilmanen (1995), Theorem 3 on p. 6. Restrict the plane to the preimage of
the open ball, so properness in that ball holds without a material boundary.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995.FlatDisk

open Filter Function MeasureTheory Metric TopologicalSpace Huisken1990
open Set hiding inclusion
open StationaryPlane (inclusion)
open scoped ContDiff Manifold ENNReal Topology

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

namespace AtRadius

variable (R : ℝ)

@[expose] public def domain : Opens P :=
  ⟨inclusion ⁻¹' ball 0 R, isOpen_ball.preimage inclusion.continuous⟩

@[expose] public def disk : domain R → ball (0 : E) R :=
  (ball (0 : E) R).restrictPreimage inclusion

@[expose] public def X (x : domain R) : E := disk R x

public theorem proper : IsProperMap (disk R) :=
  StationaryPlane.proper.restrictPreimage _

public theorem smooth : ContMDiff IP IE ∞ (X R) :=
  (contMDiff_iff_contDiff.mpr inclusion.contDiff).comp
    (TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (U := domain R) (n := ∞)).contMDiff

private theorem target (x : domain R) : (chartAt P x).target = domain R := by
  change ((chartAt P x.val).subtypeRestr (s := domain R) ⟨x⟩).target = _
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]
  exact Set.univ_inter _

private theorem chart_eq (x : domain R) {z : P} (hz : z ∈ domain R) :
    X R ∘ (chartAt P x).symm =ᶠ[𝓝 z] ⇑inclusion := by
  filter_upwards [(domain R).isOpen.mem_nhds hz] with y hy
  exact congrArg inclusion ((chartAt P x).right_inv ((target R x).symm ▸ hy))

private theorem derivative (x : domain R) :
    fderiv ℝ (X R ∘ (chartAt P x).symm) =ᶠ[𝓝 x.val] fun _ ↦ inclusion := by
  filter_upwards [(domain R).isOpen.mem_nhds x.property] with y hy
  exact (chart_eq R x hy).fderiv_eq.trans inclusion.hasFDerivAt.fderiv

public theorem immersion (x : domain R) : Injective (mfderiv IP IE (X R) x) := by
  have md : MDifferentiableAt IP IE (X R) x := (smooth R).mdifferentiable (by decide) x
  have hd : (mfderiv IP IE (X R) x : P →L[ℝ] E) = fderiv ℝ (X R ∘ (chartAt P x).symm) x.val := by
    ext v
    simp [mfderiv, ite_eq_left md, writtenInExtChartAt, extChartAt, range_id, fderivWithin_univ]
    rfl
  rw [hd, (derivative R x).eq_of_nhds]
  exact StationaryPlane.injective

private theorem hessian (x : domain R) :
    fderiv ℝ (fderiv ℝ (X R ∘ (chartAt P x).symm)) (chartAt P x x) = 0 := by
  exact (derivative R x).fderiv_eq.trans (hasFDerivAt_const _ _).fderiv

public theorem flat (x : domain R) : materialImmersionSecondFundamentalSq (X R) x = 0 := by
  simp [materialImmersionSecondFundamentalSq, chartSecondFundamentalSq, chartNormalHessian, hessian R]

public theorem minimal (x : domain R) : materialImmersionMeanCurvature (X R) x = 0 := by
  simp [materialImmersionMeanCurvature, chartMeanCurvatureVector, hessian R]

private theorem center (hR : 0 < R) : (0 : P) ∈ domain R := by
  change inclusion 0 ∈ ball (0 : E) R
  simpa using hR

public theorem component (hR : 0 < R) :
    (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).ncard = 1 := by
  let : ConnectedSpace (domain R) :=
    isConnected_iff_connectedSpace.mp
      (((convex_ball (0 : E) R).linear_preimage inclusion.toLinearMap).isConnected ⟨0, center R hR⟩)
  have h : (X R ⁻¹' ball 0 1).Nonempty :=
    ⟨⟨0, center R hR⟩, show inclusion 0 ∈ ball 0 1 by simp⟩
  have hs : (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).Subsingleton :=
    fun _ _ _ _ ↦ Subsingleton.elim _ _
  exact Set.ncard_eq_one.mpr ⟨_, hs.eq_singleton_of_mem (mem_image_of_mem _ h.some_mem)⟩

@[expose] public def area : Measure (domain R) :=
  materialImmersionArea (X R) ((smooth R).of_le (by simp))

private theorem chart_area (x : domain R) :
    area R = (volume.restrict (chartAt P x).target).map (chartAt P x).symm := by
  let c := chartAt P x
  have hs : c.source = univ := eq_univ_of_forall fun _ ↦ ⟨trivial, trivial⟩
  have hd : (fun z ↦ ENNReal.ofReal (surfaceDensity (X R ∘ c.symm) frame z)) =ᵐ[volume.restrict c.target]
      (1 : P → ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with z hz
    have h := chart_eq R x (show z ∈ (domain R : Set P) by rw [← target R x]; exact hz)
    have he : surfaceDensity (X R ∘ c.symm) frame z = surfaceDensity inclusion frame z := by
      simp only [surfaceDensity, c, h.fderiv_eq (𝕜 := ℝ)]
    simp only [he, StationaryPlane.density, ENNReal.ofReal_one, Pi.one_apply]
  have ha : (area R).restrict c.source = chartImmersionArea c (X R) :=
    materialImmersionArea_spec (X R) _ x
  rw [hs, Measure.restrict_univ, chartImmersionArea, withDensity_congr_ae hd, withDensity_one] at ha
  exact ha

public theorem ball_mass {s : ℝ} (hs : 0 < s) (hs' : s ≤ R) :
    area R (X R ⁻¹' ball 0 s) = ENNReal.ofReal (Real.pi * s ^ 2) := by
  let x : domain R := ⟨0, center R (hs.trans_le hs')⟩
  let c := chartAt P x
  have hmeas : MeasurableSet (X R ⁻¹' ball 0 s) :=
    measurableSet_ball.preimage (smooth R).continuous.measurable
  have hp : c.symm ⁻¹' (X R ⁻¹' ball 0 s) ∩ c.target = inclusion ⁻¹' ball 0 s := by
    ext y
    change (X R (c.symm y) ∈ ball 0 s ∧ y ∈ c.target) ↔ inclusion y ∈ ball 0 s
    have he (hy : y ∈ c.target) : X R (c.symm y) = inclusion y :=
      congrArg inclusion (c.right_inv hy)
    constructor
    · exact fun ⟨h, hy⟩ ↦ he hy ▸ h
    · intro h
      have hy : y ∈ c.target := by
        rw [show c.target = domain R from target R x]
        exact ball_subset_ball hs' h
      exact ⟨(he hy).symm ▸ h, hy⟩
  have h := StationaryPlane.ball_mass 0 hs
  rw [map_zero, StationaryPlane.mass, Measure.map_apply inclusion.continuous.measurable
    measurableSet_ball] at h
  rw [chart_area R x, Measure.map_apply_of_aemeasurable
    (c.continuousOn_symm.aemeasurable c.open_target.measurableSet) hmeas,
    Measure.restrict_apply' c.open_target.measurableSet, hp]
  exact h

public theorem annular_ratio (hR : 1 ≤ R) :
    materialImmersionAnnularAreaRatio (X R) (area R) 0 R = 1 := by
  let i : {s : ℝ // 1 ≤ s ∧ s ≤ R} := ⟨1, le_rfl, hR⟩
  have he (j : {s : ℝ // 1 ≤ s ∧ s ≤ R}) :
      area R (X R ⁻¹' ball 0 j.val) / ENNReal.ofReal (Real.pi * j.val ^ 2) = 1 := by
    have hj : 0 < j.val := zero_lt_one.trans_le j.property.1
    rw [ball_mass R hj j.property.2, ENNReal.div_self (by positivity) ENNReal.ofReal_ne_top]
  unfold materialImmersionAnnularAreaRatio
  refine le_antisymm (iSup_le fun j ↦ (he j).le) ?_
  exact le_iSup_of_le i (he i).ge

end AtRadius

/-! The original radius-two disk. -/

@[expose] public def domain : Opens P := AtRadius.domain 2

@[expose] public def disk : domain → ball (0 : E) 2 := AtRadius.disk 2

@[expose] public def X (x : domain) : E := disk x

public theorem proper : IsProperMap disk := AtRadius.proper 2

public theorem smooth : ContMDiff IP IE ∞ X := AtRadius.smooth 2

public theorem immersion (x : domain) : Injective (mfderiv IP IE X x) :=
  AtRadius.immersion 2 x

public theorem flat (x : domain) : materialImmersionSecondFundamentalSq X x = 0 :=
  AtRadius.flat 2 x

public theorem minimal (x : domain) : materialImmersionMeanCurvature X x = 0 :=
  AtRadius.minimal 2 x

public theorem component :
    (ConnectedComponents.mk '' (X ⁻¹' ball 0 1)).ncard = 1 :=
  AtRadius.component 2 (by norm_num)

@[expose] public def area : Measure domain := AtRadius.area 2

public theorem ball_mass {s : ℝ} (hs : 0 < s) (hs' : s ≤ 2) :
    area (X ⁻¹' ball 0 s) = ENNReal.ofReal (Real.pi * s ^ 2) :=
  AtRadius.ball_mass 2 hs hs'

public theorem annular_ratio :
    materialImmersionAnnularAreaRatio X area 0 2 = 1 :=
  AtRadius.annular_ratio 2 (by norm_num)

end LeanGeometry.Ilmanen1995.FlatDisk
