module

public import LeanGeometry.Ilmanen1995.MaterialVarifoldFirstVariation
public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
public import LeanGeometry.Ilmanen1995.AmbientCurvatureScaling
import all LeanGeometry.Ilmanen1995.ClopenSliceRestriction
import all LeanGeometry.Ilmanen1995.SmoothMaterialImmersionArea
import Mathlib.Tactic.NormNum

/-! # First variation on an open material portion with compact pullback -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}

open TopologicalSpace (Opens)

set_option maxHeartbeats 800000 in
private theorem firstVariation_open_aux (U : Opens M) (hn : Nonempty U)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hK : IsCompact ((U:Set M) ∩ S.position ⁻¹' tsupport Y)) :
    (∫ x in (U:Set M), surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x) ∂S.area) =
      -(∫ x in (U:Set M), ⟪S.meanCurvature x, Y (S.position x)⟫_ℝ ∂S.area) := by
  let a (i : ℕ) := (S.charts i).subtypeRestr hn
  let q (i : ℕ) := measurableChartInverse (a i)
  let G := S.position ∘ (Subtype.val : U → M)
  let μ := S.area.comap (Subtype.val : U → M)
  obtain ⟨hv,hChart,hm,hq,hTrans,hSmooth,hInd,hFinite,hArea,hg⟩ := open_slice_data U S hn
  let H := materialMeanCurvature a q hv G
  let P := materialSurfacePlane a q hv G hInd
  have ht (i j) : ContDiffOn ℝ 1 ((a i).symm.trans (a j))
      ((a i).symm.trans (a j)).source := (hTrans i j).of_le (by norm_num)
  have hG : Continuous G := S.proper.continuous.comp continuous_subtype_val
  have hP : Continuous P := continuous_materialSurfacePlane a q hv G hInd hq ht hSmooth
  have hEq (x : U) : H x = S.meanCurvature x.val ∧ P x = S.tangentPlane x.val := by
    obtain ⟨i,hix⟩ := hv x
    have hx : x.val ∈ (S.charts i).source := by
      change x ∈ ((S.charts i).subtypeRestr hn).source at hix
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at hix
    have he := hg i _ ((a i).map_source hix)
    constructor
    · unfold H meanCurvature
      rw [materialMeanCurvature_eq_chart a q hv G hq hTrans hSmooth hInd hix,
        materialMeanCurvature_eq_chart _ _ _ _ S.inverse_eq S.transitions S.smooth
          S.frameIndependent hx]
      exact chartMeanCurvatureVector_congr_of_eventuallyEq he _
    unfold P tangentPlane
    rw [materialSurfacePlane_eq_chart a q hv G hInd hq ht hSmooth hix,
      materialSurfacePlane_eq_chart _ _ _ _ _ S.inverse_eq
        (fun i j ↦ (S.transitions i j).of_le (by norm_num)) S.smooth hx]
    apply Subtype.ext
    have hfd : fderiv ℝ (G ∘ q i) (a i x) = fderiv ℝ (S.position ∘ S.inverse i) (S.charts i x.val) :=
      he.fderiv_eq
    simp only [chartSurfacePlane,SurfacePlane.ofSubmodule,hfd]
  have hK' : IsCompact (G ⁻¹' tsupport Y) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show G = S.position ∘ Subtype.val from rfl,preimage_comp,image_preimage_eq_inter_range,
      Subtype.range_coe,inter_comm]
    exact hK
  have he := (firstVariation_immersedMaterialSurfaceVarifold_of_compact_preimage
    a q hv G hG hChart hm hq hTrans hSmooth hInd μ hArea Y hY hK').2.2
  change (∫ p, surfaceVarifoldDivergence Y p ∂μ.map (fun x ↦ (G x,P x))) =
    -(∫ x, ⟪H x,Y (G x)⟫_ℝ ∂μ) at he
  rw [integral_map (hG.prodMk hP).measurable.aemeasurable
    (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable] at he
  simp_rw [fun x ↦ (hEq x).1,fun x ↦ (hEq x).2] at he
  rw [← integral_subtype_comap U.isOpen.measurableSet,← integral_subtype_comap U.isOpen.measurableSet]
  exact he

/-- First variation restricted to an open part of the material surface.
Compactness is only required over the support of the field, inside this part. -/
public theorem firstVariation_on_open {U : Set M} (hU : IsOpen U)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hK : IsCompact (U ∩ S.position ⁻¹' tsupport Y)) :
    (∫ x in U, surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x) ∂S.area) =
      -(∫ x in U, ⟪S.meanCurvature x, Y (S.position x)⟫_ℝ ∂S.area) := by
  rcases U.eq_empty_or_nonempty with rfl | h
  · simp
  exact firstVariation_open_aux ⟨U,hU⟩ h.to_subtype hY hK

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
