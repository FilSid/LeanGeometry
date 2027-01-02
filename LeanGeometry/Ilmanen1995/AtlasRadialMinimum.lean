module

public import LeanGeometry.Ilmanen1995.PositiveRadialHessian
public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialLog
import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Critical points of the atlas radial function
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : EmbeddedShrinkerChartAtlas E) (q : E)

/-- Smoothness in the atlas's native real model. -/
public theorem contMDiff_radialSq : ContMDiff IP IR ∞ (atlasRadialSq A q) :=
  ((contDiff_norm_sq ℝ).div_const 2).contMDiff.comp (A.contMDiff_immersion.sub contMDiff_const)

private theorem radialSq_chart (x : A.manifold) :
    let i := A.chosenIdx x
    let a := A.sheetChart i x
    (mfderiv IP IR (atlasRadialSq A q) x : Plane →L[ℝ] ℝ) =
      fderiv ℝ (fun y ↦ ‖A.G i y - q‖ ^ 2 / 2) a := by
  intro i a
  let e := chartAt Plane x
  have ht := e.map_source (mem_chart_source Plane x)
  have hloc : atlasRadialSq A q ∘ e.symm =ᶠ[𝓝 a] fun y ↦ ‖A.G i y - q‖ ^ 2 / 2 := by
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    have hy' : y ∈ A.V i := by rw [← A.sheetChart_target]; exact hy
    change ‖A.immersion ((A.sheetChart i).symm y) - q‖ ^ 2 / 2 = _
    rw [atlas_immersion_comp_sheetChart_symm A i hy']
  refine Eq.trans ?_ (hloc.fderiv_eq (𝕜 := ℝ))
  have hd := (A.contMDiff_radialSq q x).mdifferentiableAt (by simp)
  ext v
  simp only [mfderiv, ite_eq_left hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, writtenInExtChartAt, extChartAt_model_space_eq_id,
    extChartAt_coe, extChartAt_coe_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
  rfl

/-- The complex-chart transversality condition used in the annular estimates
is exactly noncriticality in the original model. -/
public theorem regular_radialSq_iff (x : A.manifold) :
    (letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
     mfderiv IC IR (atlasRadialSq A q) x ≠ 0) ↔ mvfderiv IP (atlasRadialSq A q) x ≠ 0 := by
  refine Iff.trans (radial_sq_mfderiv_ne_zero_iff A q x) ?_
  refine Iff.trans ?_ mvfderiv_eq_zero_iff.not.symm
  let i := A.chosenIdx x
  let e := A.sheetChart i
  have hs : x ∈ e.source := mem_chart_source Plane x
  have ha : e x ∈ A.V i := by rw [← A.sheetChart_target]; exact e.map_source hs
  have hF := ((A.smooth i).contDiffAt ((A.isOpen_V i).mem_nhds ha)).differentiableAt (by simp)
  have hval : A.G i (e x) = A.immersion x := by
    rw [← atlas_immersion_comp_sheetChart_symm A i ha, e.left_inv hs]
  change (∃ v : Plane, ⟪fderiv ℝ (A.G i) (e x) v, A.immersion x - q⟫_ℝ ≠ 0) ↔
    (mfderiv IP IR (atlasRadialSq A q) x : Plane →L[ℝ] ℝ) ≠ 0
  refine Iff.trans ?_ (iff_of_eq (congrArg (· ≠ 0) (A.radialSq_chart q x)).symm)
  change _ ↔ fderiv ℝ (fun y ↦ ‖A.G i y - q‖ ^ 2 / 2) (e x) ≠ 0
  constructor
  · rintro ⟨v, hv⟩ h
    apply hv
    rw [← hval, ← fderiv_chartRadialSq_apply hF]
    exact DFunLike.congr_fun h v
  · intro h
    by_contra! hz
    apply h
    apply ContinuousLinearMap.ext
    intro v
    exact (fderiv_chartRadialSq_apply (q := q) hF v).trans (by rw [hval]; exact hz v)

/-- Pointwise curvature control rules out saddles and maxima. -/
public theorem strict_min_radialSq_of_critical (x : A.manifold)
    (hk : let i := A.chosenIdx x
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i x)) *
        ‖A.immersion x - q‖ < 1)
    (hc : mvfderiv IP (atlasRadialSq A q) x = 0) :
    ∀ᶠ y in 𝓝 x, atlasRadialSq A q y ≤ atlasRadialSq A q x → y = x := by
  let i := A.chosenIdx x
  let e := A.sheetChart i
  have hs : x ∈ e.source := mem_chart_source Plane x
  have ha (y) (hy : y ∈ e.source) : e y ∈ A.V i := by
    rw [← A.sheetChart_target]; exact e.map_source hy
  have hv (y) (hy : y ∈ e.source) : A.G i (e y) = A.immersion y := by
    rw [← atlas_immersion_comp_sheetChart_symm A i (ha y hy), e.left_inv hy]
  have hc' : fderiv ℝ (fun y ↦ ‖A.G i y - q‖ ^ 2 / 2) (e x) = 0 :=
    (A.radialSq_chart q x).symm.trans (mvfderiv_eq_zero_iff.mp hc)
  have hmin := strict_min_chartRadialSq_of_critical basis
    ((A.isOpen_V i).mem_nhds (ha x hs)) (A.smooth i)
    (regular_immersion_fderiv_injective A i (ha x hs)) (by rw [hv x hs]; exact hk) hc'
  filter_upwards [e.open_source.mem_nhds hs, (e.continuousAt hs).eventually hmin] with y hy h hle
  rw [hv x hs, hv y hy] at h
  exact e.injOn hy hs (h hle)

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
