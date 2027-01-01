module

public import LeanGeometry.Ilmanen1995.MaterialVarifoldFirstVariation
public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
import LeanGeometry.Geometry.Submanifold.Variation.MaterialVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Integrated bounds from arbitrary compactly supported material fields

The field may depend on the actual tangent plane of the immersed sheet.
The chartwise inequality avoids choosing extensions across intersections.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold
open Huisken1990 (chartGradient surfaceDensity dualTangent contDiffAt_dualTangent)
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integrable_variation_cutoff {F Z : P → E} {U : Set P}
    (ho : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hZ : ContDiffOn ℝ 1 Z U)
    (hi : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (frame i)))
    {c : P → ℝ} (hc : Continuous c) (hk : HasCompactSupport c) (hs : tsupport c ⊆ U) :
    Integrable (fun x ↦ c x * (surfaceDensity F frame x *
      (chartTangentDivergence F frame Z x + ⟪chartMeanCurvatureVector F frame x, Z x⟫_ℝ))) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hk.mul_right
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport c
  · have hu := hs hx
    have hf := hF.contDiffAt (ho.mem_nhds hu)
    have hz := hZ.contDiffAt (ho.mem_nhds hu)
    let v (i : Fin 2) (y : P) := fderiv ℝ F y (frame i)
    have hv (i) : ContDiffAt ℝ 1 (v i) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hg : ContinuousAt (fun y ↦ Matrix.gram ℝ (fun i ↦ v i y)) x :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (hv i).continuousAt.inner (hv j).continuousAt
    have hd : ContinuousAt (surfaceDensity F frame) x :=
      (continuous_id.matrix_det.continuousAt.comp hg).sqrt
    apply hc.continuousAt.mul
    apply hd.mul
    refine ContinuousAt.add ?_ ((continuousAt_chartMeanCurvatureVector hf frame
      (hi _ hu)).inner hz.continuousAt)
    unfold chartTangentDivergence
    apply tendsto_finsetSum
    intro i _
    exact ((contDiffAt_dualTangent hv (hi _ hu) i).continuousAt).inner
      ((hz.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const)
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds hx] with y hy
    rw [show c y = 0 from notMem_support.mp (fun h ↦ hy (subset_tsupport c h)), zero_mul]

namespace ProperImmersedSurfaceSlice
variable {M : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

set_option maxHeartbeats 700000 in
/-- A compactly supported material density bounded by the first variation of
a compactly supported material vector field has nonpositive integral. -/
public theorem integral_le_zero_of_material_variation (S : ProperImmersedSurfaceSlice M E)
    {Z : M → E} {w : M → ℝ} (hZ : Continuous Z) (hkZ : HasCompactSupport Z)
    (hw : Continuous w) (hkw : HasCompactSupport w)
    (hdZ : ∀ i, ContDiffOn ℝ 1 (Z ∘ S.inverse i) (S.charts i).target)
    (hle : ∀ i z, z ∈ (S.charts i).target →
      w (S.inverse i z) ≤ chartTangentDivergence (S.position ∘ S.inverse i) frame
        (Z ∘ S.inverse i) z +
        ⟪chartMeanCurvatureVector (S.position ∘ S.inverse i) frame z, Z (S.inverse i z)⟫_ℝ) :
    (∫ x, w x ∂S.area) ≤ 0 := by
  classical
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  let a := S.charts
  let p := S.inverse
  let F := S.position
  have hUnion : (⋃ i, (a i).source) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  obtain ⟨n, j, χ, U, hOpen, hLU, hSum, hχ⟩ :=
    exists_material_cutoff_partition_of_isCompact a hUnion S.chartSmooth (hkZ.union hkw)
  let C (i : Fin n) := materialChartCutoff (a (j i)) (χ i)
  have hχc (i : Fin n) : Continuous (χ i) := (hχ i).2.2.2.1.continuous
  have hχD (i : Fin n) (l : ℕ) : ContDiffOn ℝ 1 (χ i ∘ p l) (a l).target := by
    have hh := (hχ i).2.2.2.1.comp_contMDiffOn (S.chartSmooth l)
    exact (hh.contDiffOn.of_le (by simp)).congr (fun z hz ↦ congrArg (χ i) (S.inverse_eq l hz))
  have hCEq (i : Fin n) : EqOn (C i) (χ i ∘ p (j i)) (a (j i)).target := by
    intro z hz
    rw [show C i z = _ from materialChartCutoff_apply_of_mem_target _ _ hz]
    exact congrArg (χ i) (S.inverse_eq _ hz).symm
  have hCS (i : Fin n) : tsupport (C i) ⊆ (a (j i)).target :=
    (materialChartCutoff_support (a (j i)) (χ i) (hχ i).2.1 (hχ i).2.2.1).2.1.trans
      (materialChartCutoff_support (a (j i)) (χ i) (hχ i).2.1 (hχ i).2.2.1).2.2
  have hF₁ (i) : ContDiffOn ℝ 1 (F ∘ p i) (a i).target := (S.smooth i).of_le (by norm_num)
  have hImm (i : ℕ) (z : P) (hz : z ∈ (a i).target) :
      Injective (fderiv ℝ (F ∘ p i) z) := by
    have he : frame = ⇑(Module.Basis.finTwoProd ℝ) := by funext l; fin_cases l <;> simp
    exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (F ∘ p i) z).toLinearMap)
      (by rw [he, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)
  let flux (i : Fin n) := (a (j i)).target.indicator (fun z ↦
    ⟪chartGradient (F ∘ p (j i)) frame (χ i ∘ p (j i)) z, Z (p (j i) z)⟫_ℝ *
      surfaceDensity (F ∘ p (j i)) frame z)
  have hEach (i : Fin n) : (∫ x, χ i x * w x ∂S.area) ≤ -(∫ z, flux i z) := by
    let l := j i
    have hm := integrable_and_integral_gramArea_chart (a l) (p l) (S.inverseMeasurable l)
      F (hF₁ _) (S.area_chart _) (fun x ↦ χ i x * w x) ((hχc i).measurable.mul hw.measurable)
      (fun _ hx ↦ (hχ i).2.2.1 (subset_tsupport _ (left_ne_zero_of_mul hx)))
    have hf : flux i = (fun z ↦ surfaceDensity (F ∘ p l) frame z *
        ⟪chartGradient (F ∘ p l) frame (C i) z, (Z ∘ p l) z⟫_ℝ) := by
      funext z
      by_cases hz : z ∈ (a l).target
      · have heq : C i =ᶠ[𝓝 z] χ i ∘ p l :=
          ((a l).open_target.eventually_mem hz).mono fun _ hy ↦ hCEq i hy
        simp only [flux, l, indicator_of_mem hz, chartGradient, heq.fderiv_eq, comp_apply]
        exact mul_comm _ _
      · have hDz : fderiv ℝ (C i) z = 0 := fderiv_of_notMem_tsupport ℝ
          (fun h ↦ hz (hCS i h))
        change z ∉ (a (j i)).target at hz
        simp only [flux, indicator_of_notMem hz, chartGradient, hDz, zero_apply, zero_smul,
          Finset.sum_const_zero, inner_zero_left, mul_zero]
    have hC : ContDiff ℝ 1 (C i) := (hχ i).2.2.2.2.of_le (by simp)
    have hK := hasCompactSupport_materialChartCutoff _ _ (hχ i).2.1 (hχ i).2.2.1
    let : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    rw [hm.2, hf, ← GMT.MeanCurvatureFlow.firstVariation_material_with_cutoff volume frame
      (a l).open_target (S.smooth l) (hdZ l) (S.frameIndependent l) hC hK (hCS i)]
    apply integral_mono (hm.1.mp (((hχc i).mul hw).integrable_of_hasCompactSupport
      (hχ i).2.1.mul_right)) (integrable_variation_cutoff (a l).open_target
        (S.smooth l) (hdZ l) (S.frameIndependent l) hC.continuous hK (hCS i))
    intro z
    dsimp only
    by_cases hz : z ∈ (a l).target
    · rw [indicator_of_mem hz, hCEq i hz]
      simp only [comp_apply]
      rw [mul_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle _ _ hz)
        (Real.sqrt_nonneg _)) ((hχ i).1 _)
    · have h0 : C i z = 0 := materialChartCutoff_apply_of_notMem_target _ _ hz
      rw [indicator_of_notMem hz, h0, zero_mul]
  have hFlux (i : Fin n) := continuous_and_integrable_materialPartitionFlux_of_compact_support
    (a (j i)) (p (j i)) (S.inverse_eq _) F Z (χ i) hZ (S.smooth _) (S.frameIndependent _)
    (hχD i _) (hχ i).2.2.1 (hχ i).2.1
  have hCancel : (∑ i, ∫ z, flux i z) = 0 :=
    sum_integral_gramArea_partitionFlux_eq_zero S.area a p S.inverseMeasurable S.inverse_eq
      (fun i j ↦ (S.transitions i j).of_le (by norm_num)) F Z j χ hF₁ S.area_chart hImm
      (fun i l ↦ (hχD i l).differentiableOn one_ne_zero) (fun i ↦ (hχ i).2.2.1)
      (hUnion ▸ subset_univ _) (fun x hx ↦
        (hOpen.eventually_mem (hLU (.inl (subset_tsupport _ hx)))).mono hSum)
      (fun i ↦ (hFlux i).1.measurable) (fun i ↦ (hFlux i).2)
  calc
    _ = ∫ x, ∑ i, χ i x * w x ∂S.area := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← Finset.sum_mul]
      by_cases hx : x ∈ tsupport w
      · rw [hSum _ (hLU (.inr hx)), one_mul]
      · rw [show w x = 0 from notMem_support.mp (fun h ↦ hx (subset_tsupport _ h)), mul_zero]
    _ = ∑ i, ∫ x, χ i x * w x ∂S.area := integral_finsetSum _ fun i _ ↦
      ((hχc i).mul hw).integrable_of_hasCompactSupport (hχ i).2.1.mul_right
    _ ≤ ∑ i, -(∫ z, flux i z) := Finset.sum_le_sum fun i _ ↦ hEach i
    _ = _ := by rw [Finset.sum_neg_distrib, hCancel, neg_zero]

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
