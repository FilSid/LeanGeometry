module

public import LeanGeometry.Ilmanen1995.NormalizedRadialCoarea
public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
import all LeanGeometry.Ilmanen1995.NativeMaterialSeamCancellation

/-! # A common material radial coarea kernel above the unit level -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E) (y : E) (R : ℝ)

/-- The centered immersion in units of the reference radius. -/
@[expose] public noncomputable def radialNormalizedPosition (x : M) : E := R⁻¹ • (S.position x-y)

/-- The radial coordinate used for coarea. On every level above one it
is precisely the distance divided by the reference radius. -/
@[expose] public noncomputable def radialSmoothCoordinate (x : M) : ℝ :=
  smoothAnnularRadius (S.radialNormalizedPosition y R x)

/-- One radial coarea kernel with all chart data required to recover
native arclength on its individual regular material levels. No upper
bound on the radius is imposed. -/
public structure RadialCoareaKernel where
  gradient : M → E
  chart : ℕ → OpenPartialHomeomorph M Plane
  inverse : ℕ → Plane → M
  slice : ℝ → Measure M
  continuous_gradient : Continuous gradient
  chart_gradient : ∀ i z, z ∈ (S.charts i).target →
    gradient (S.inverse i z) =
      Huisken1990.chartGradient (S.radialNormalizedPosition y R ∘ S.inverse i) frame
        (S.radialSmoothCoordinate y R ∘ S.inverse i) z
  inverse_measurable : ∀ i, Measurable (inverse i)
  inverse_read : ∀ i, EqOn (inverse i) (chart i).symm (chart i).target
  first_read : ∀ i, EqOn (Prod.fst ∘ chart i) (S.radialSmoothCoordinate y R) (chart i).source
  normalized_immersion : ∀ j, ContDiffOn ℝ 1
    (S.radialNormalizedPosition y R ∘ inverse j) (chart j).target
  to_product : ∀ i j, ContDiffOn ℝ 1 ((S.charts i).symm.trans (chart j))
    ((S.charts i).symm.trans (chart j)).source
  to_atlas : ∀ i j, ContDiffOn ℝ 1 ((chart i).symm.trans (S.charts j))
    ((chart i).symm.trans (S.charts j)).source
  slice_chart : ∀ j u, (slice u).restrict (chart j).source =
    (volume.withDensity (fun s ↦ coareaSliceDensity
      (S.radialNormalizedPosition y R ∘ inverse j) (chart j).target (u,s))).map
        (fun s ↦ inverse j (u,s))
  slice_support : ∀ u, (slice u).restrict ((S.radialSmoothCoordinate y R) ⁻¹' {u}) = slice u
  cover_regular : (⋃ i, (chart i).source) = {x : M | ∃ i, x ∈ (S.charts i).source ∧
    fderiv ℝ (S.radialSmoothCoordinate y R ∘ S.inverse i) (S.charts i x) ≠ 0}
  ae_regular : ∀ᵐ u : ℝ ∂volume,
    (S.radialSmoothCoordinate y R) ⁻¹' {u} ⊆ ⋃ i, (chart i).source
  coarea : ∀ w : M → ℝ≥0∞, Measurable w →
    Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
    (∫⁻ x, w x * ENNReal.ofReal ‖gradient x‖ ∂(ENNReal.ofReal ((R⁻¹)^2) • S.area)) =
      ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u

variable {R}

/-- The common kernel comes from the given material slice and its exact
scaled Gram area. Both directions of the chart transition are retained. -/
public theorem exists_radialCoareaKernel
    [SecondCountableTopology M] [BorelSpace M] [Nonempty M] (hR : 0 < R) :
    Nonempty (S.RadialCoareaKernel y R) := by
  let X := S.radialNormalizedPosition y R
  let f := S.radialSmoothCoordinate y R
  have hX (i : ℕ) : ContDiffOn ℝ 2 (X ∘ S.inverse i) (S.charts i).target :=
    contDiffOn_const.smul ((S.smooth i).sub contDiffOn_const)
  have hf (i : ℕ) : ContDiffOn ℝ 2 (f ∘ S.inverse i) (S.charts i).target :=
    contDiff_smoothAnnularRadius.comp_contDiffOn (hX i)
  have hfC : Continuous f := (contDiff_smoothAnnularRadius (n := 1)).continuous.comp
    (continuous_const.smul (S.proper.continuous.sub continuous_const))
  have hCover : (⋃ i, (S.charts i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  have hCoord (i j : ℕ) : ContDiffOn ℝ 1 ((S.charts i).symm.trans (S.charts j))
      ((S.charts i).symm.trans (S.charts j)).source := (S.transitions i j).of_le (by decide)
  have hImm (i : ℕ) (z : Plane) (hz : z ∈ (S.charts i).target) :
      Injective (fderiv ℝ (X ∘ S.inverse i) z) := by
    have hD := (S.smooth i).differentiableOn (by decide)
      |>.differentiableAt ((S.charts i).open_target.mem_nhds hz)
    change Injective (fderiv ℝ (fun w ↦ R⁻¹ • ((S.position ∘ S.inverse i) w-y)) z)
    rw [fderiv_fun_const_smul (hD.sub_const y),fderiv_sub_const]
    exact (smul_right_injective E (inv_ne_zero hR.ne')).comp (native_chart_immersion S i hz)
  obtain ⟨G,hG,hGChart⟩ := exists_continuous_material_gradient S.charts hCover hCoord S.inverse
    S.inverse_eq X hX hImm f (fun i ↦ (hf i).of_le (by decide))
  let g (x : M) := ENNReal.ofReal ‖G x‖
  let A (i : ℕ) := (volume.withDensity (coareaAreaDensity (X ∘ S.inverse i) (S.charts i).target)).map
    (S.inverse i)
  let μ := Measure.sum fun i ↦ (A i).restrict (disjointed (fun j ↦ (S.charts j).source) i)
  let reg := {x : M | ∃ i, x ∈ (S.charts i).source ∧ fderiv ℝ (f ∘ S.inverse i) (S.charts i x) ≠ 0}
  obtain ⟨hArea,e,q,slice,hReg,hCharts,hProd,_,hAtoE,hEtoA,_,_,hArc,hSupport,hAe,hCoarea⟩ :=
    exists_lintegral_coarea_material_atlas_with_smooth_product S.charts hCover hCoord S.inverse
      S.inverseMeasurable S.inverse_eq X (fun i ↦ (hX i).of_le (by decide)) hImm f hfC.measurable hf
      g hG.norm.measurable.ennreal_ofReal
      (fun i z hz ↦ congrArg (fun v : E ↦ ENNReal.ofReal ‖v‖) (hGChart i z hz))
  have hArea' (i : ℕ) : (ENNReal.ofReal ((R⁻¹)^2) • S.area).restrict (S.charts i).source = A i :=
    normalized_gramArea_restrict S.area _ _ (S.inverse i) (S.inverseMeasurable i)
      S.position (S.area_chart i) y R⁻¹
  have hμ : μ = ENNReal.ofReal ((R⁻¹)^2) • S.area := by
    apply measure_eq_of_restrict_countable_cover_eq (fun i ↦ (S.charts i).source)
      (fun i ↦ (S.charts i).open_source.measurableSet)
    · rw [hCover,Measure.restrict_univ]
    · rw [hCover,Measure.restrict_univ]
    · intro i
      exact (hArea i).trans (hArea' i).symm
  have hS (u : ℝ) : (slice u).restrict (f ⁻¹' {u}) = slice u := by
    rw [← hSupport u]
    have hM : MeasurableSet (f ⁻¹' {u}) := hfC.measurable (measurableSet_singleton _)
    have hE : f ⁻¹' {u} ∩ (reg ∩ f ⁻¹' {u}) = reg ∩ f ⁻¹' {u} :=
      inter_eq_right.mpr inter_subset_right
    rw [Measure.restrict_restrict hM,hE]
  exact ⟨⟨G,e,q,slice,hG,hGChart,fun i ↦ (hCharts i).1,fun i ↦ (hCharts i).2.1,
    fun i ↦ (hCharts i).2.2,hProd,hAtoE,hEtoA,hArc,hS,hReg,
      (by simpa only [hReg] using hAe), (by simpa only [← hμ] using hCoarea)⟩⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
