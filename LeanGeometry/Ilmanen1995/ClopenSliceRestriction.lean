module

public import LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
import all LeanGeometry.Ilmanen1995.SmoothMaterialImmersionArea
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! # Restriction of a proper material immersion to an open and closed subset -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff ENNReal Manifold
open TopologicalSpace (Opens)

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (U : Opens M) (hU : Nonempty U) (e : OpenPartialHomeomorph M Plane)
  (F : M → E) (μ : Measure M) (p : Plane → M)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem open_position_eq (hp : EqOn p e.symm e.target)
    (q : Plane → U) (hq : EqOn q (e.subtypeRestr hU).symm (e.subtypeRestr hU).target) :
    EqOn (Subtype.val ∘ q) p (e.subtypeRestr hU).target := by
  intro z hz
  rw [comp_apply,hq hz,hp hz.1]
  exact e.subtypeRestr_symm_apply hU hz

private theorem open_area_chart (hp : EqOn p e.symm e.target) (hp' : Measurable p)
    (hμ : μ.restrict e.source = (volume.withDensity (coareaAreaDensity (F ∘ p) e.target)).map p)
    (q : Plane → U) (hq : EqOn q (e.subtypeRestr hU).symm (e.subtypeRestr hU).target)
    (hq' : Measurable q) :
    (μ.comap (Subtype.val : U → M)).restrict (e.subtypeRestr hU).source =
      (volume.withDensity (coareaAreaDensity (F ∘ Subtype.val ∘ q) (e.subtypeRestr hU).target)).map q := by
  let f := (Subtype.val : U → M)
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  ext A hA
  have hA' := hf.measurableSet_image.mpr hA
  rw [Measure.restrict_apply hA, hf.comap_apply, e.subtypeRestr_source, image_inter_preimage,
    ← Measure.restrict_apply hA', hμ, Measure.map_apply hp' hA', Measure.map_apply hq' hA,
    withDensity_apply _ (hp' hA'), withDensity_apply _ (hq' hA),
    ← lintegral_indicator (hp' hA'), ← lintegral_indicator (hq' hA)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ (e.subtypeRestr hU).target
  · have heq := open_position_eq U hU e p hp q hq
    have hiff : z ∈ p ⁻¹' (f '' A) ↔ z ∈ q ⁻¹' A := by
      rw [mem_preimage,← heq hz]
      exact hf.injective.mem_set_image
    have hg : F ∘ Subtype.val ∘ q =ᶠ[𝓝 z] F ∘ p :=
      ((e.subtypeRestr hU).open_target.eventually_mem hz).mono fun w hw ↦ congrArg F (heq hw)
    by_cases hm : z ∈ p ⁻¹' (f '' A)
    · rw [indicator_of_mem hm,indicator_of_mem (hiff.mp hm)]
      simp only [coareaAreaDensity, indicator_of_mem hz,indicator_of_mem hz.1,
        Huisken1990.surfaceDensity,hg.fderiv_eq (𝕜 := ℝ)]
    rw [indicator_of_notMem hm,indicator_of_notMem (hiff.not.mp hm)]
  have hn : z ∈ p ⁻¹' (f '' A) → z ∉ e.target := by
    rintro ⟨w,_,hw⟩ h
    apply hz
    refine ⟨h,?_⟩
    change e.symm z ∈ (U.openPartialHomeomorphSubtypeCoe hU).target
    rw [U.openPartialHomeomorphSubtypeCoe_target,← hp h,← hw]
    exact w.property
  simp only [coareaAreaDensity]
  by_cases he : z ∈ p ⁻¹' (f '' A)
  · rw [indicator_of_mem he,indicator_of_notMem (hn he)]
    simp [indicator,hz]
  simp [indicator,he,hz]

variable [ChartedSpace Plane M]

private theorem open_slice_data
    (S : ProperImmersedSurfaceSlice M E) (hn : Nonempty U) :
    let a (i : ℕ) := (S.charts i).subtypeRestr hn
    let q (i : ℕ) := measurableChartInverse (a i)
    let G := S.position ∘ (Subtype.val : U → M)
    let μ := S.area.comap (Subtype.val : U → M)
    (∀ x, ∃ i, x ∈ (a i).source) ∧
    (∀ i, ContMDiffOn planeModel planeModel ∞ (a i).symm (a i).target) ∧
    (∀ i, Measurable (q i)) ∧ (∀ i, EqOn (q i) (a i).symm (a i).target) ∧
    (∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source) ∧
    (∀ i, ContDiffOn ℝ 2 (G ∘ q i) (a i).target) ∧
    (∀ i z, z ∈ (a i).target → LinearIndependent ℝ (fun j ↦ fderiv ℝ (G ∘ q i) z (frame j))) ∧
    IsFiniteMeasureOnCompacts μ ∧
    (∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (G ∘ q i) (a i).target)).map (q i)) ∧
    ∀ i z, z ∈ (a i).target → G ∘ q i =ᶠ[𝓝 z] S.position ∘ S.inverse i := by
  intro a q G μ
  have hq (i) : EqOn (q i) (a i).symm (a i).target := eqOn_measurableChartInverse (a i)
  have hm (i) : Measurable (q i) := measurable_measurableChartInverse (a i)
  have he (i) : EqOn ((S.position ∘ Subtype.val) ∘ q i) (S.position ∘ S.inverse i) (a i).target :=
    fun z hz ↦ congrArg S.position (open_position_eq U hn (S.charts i) (S.inverse i)
      (S.inverse_eq i) (q i) (hq i) hz)
  have hg (i) (z) (hz : z ∈ (a i).target) :
      (S.position ∘ Subtype.val) ∘ q i =ᶠ[𝓝 z] S.position ∘ S.inverse i :=
    ((a i).open_target.eventually_mem hz).mono fun _ hw ↦ he i hw
  have hv (x : U) : ∃ i, x ∈ (a i).source := by
    obtain ⟨i,hi⟩ := S.cover x.val
    exact ⟨i, by simp only [a,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage,hi]⟩
  have hChart (i) : ContMDiffOn planeModel planeModel ∞ (a i).symm (a i).target := by
    have h := ((S.chartSmooth i).mono ((S.charts i).subtypeRestr_target_subset hn)).congr
      (f₁ := Subtype.val ∘ (a i).symm) (fun _ hz ↦ (S.charts i).subtypeRestr_symm_apply hn hz)
    exact fun z hz ↦ (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp (h z hz)
  have hTrans (i j) : ContDiffOn ℝ 2 ((a i).symm.trans (a j))
      ((a i).symm.trans (a j)).source := by
    apply ((S.transitions i j).mono _).congr
    · intro z hz
      exact congrArg (S.charts j) ((S.charts i).subtypeRestr_symm_apply hn hz.1)
    intro z hz
    refine ⟨hz.1.1,?_⟩
    change (S.charts i).symm z ∈ (S.charts j).source
    rw [← (S.charts i).subtypeRestr_symm_apply hn hz.1]
    have h : (a i).symm z ∈ ((S.charts j).subtypeRestr hn).source := hz.2
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at h
  have hFinite : IsFiniteMeasureOnCompacts (S.area.comap (Subtype.val : U → M)) := by
    let := S.area_compact_finite
    constructor
    intro K hK
    have hf : MeasurableEmbedding (Subtype.val : U → M) :=
      MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
    rw [hf.comap_apply]
    exact (hK.image continuous_subtype_val).measure_lt_top
  refine ⟨hv,hChart,hm,hq,hTrans,fun i ↦ ((S.smooth i).mono
    ((S.charts i).subtypeRestr_target_subset hn)).congr (fun _ hz ↦ he i hz),?_,hFinite,
    fun i ↦ open_area_chart U hn _ _ _ _ (S.inverse_eq i) (S.inverseMeasurable i)
      (S.area_chart i) _ (hq i) (hm i),hg⟩
  intro i z hz
  rw [show G = S.position ∘ Subtype.val from rfl,(hg i z hz).fderiv_eq]
  exact S.frameIndependent i z hz.1

private theorem exists_clopen_restriction [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (hc : IsClosed (U : Set M)) (hn : Nonempty U) :
    ∃ T : ProperImmersedSurfaceSlice U E, T.position = S.position ∘ Subtype.val ∧
      T.area = S.area.comap Subtype.val ∧
      ∀ x : U, T.secondFundamentalSq x = S.secondFundamentalSq x.val := by
  let a (i : ℕ) := (S.charts i).subtypeRestr hn
  let q (i : ℕ) := measurableChartInverse (a i)
  obtain ⟨hv,hChart,hm,hq,hTrans,hSmooth,hInd,hFinite,hArea,hg⟩ := open_slice_data U S hn
  let T : ProperImmersedSurfaceSlice U E := {
    charts := a, inverse := q, cover := hv
    position := S.position ∘ Subtype.val
    proper := S.proper.comp hc.isClosedEmbedding_subtypeVal.isProperMap
    chartSmooth := hChart, inverseMeasurable := hm, inverse_eq := hq
    transitions := hTrans
    smooth := hSmooth, frameIndependent := hInd
    area := S.area.comap Subtype.val
    area_compact_finite := hFinite
    area_chart := hArea }
  refine ⟨T,rfl,rfl,?_⟩
  intro x
  obtain ⟨i,hix⟩ := hv x
  have hx : x.val ∈ (S.charts i).source := by
    change x ∈ ((S.charts i).subtypeRestr hn).source at hix
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at hix
  rw [T.secondFundamentalSq_eq_chart (i := i) hix,S.secondFundamentalSq_eq_chart hx]
  exact chartSecondFundamentalSq_congr_of_eventuallyEq (hg i _ ((a i).map_source hix)) _

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
