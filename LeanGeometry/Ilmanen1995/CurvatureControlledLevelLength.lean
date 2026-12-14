module

public import LeanGeometry.Ilmanen1995.RegularMaterialScalarLevel
public import LeanGeometry.Ilmanen1995.ProperSliceScalarCoarea
public import LeanGeometry.Ilmanen1995.SmallCurvatureMaterialNeighborhood
import LeanGeometry.Ilmanen1995.CoareaGoodLevelSelection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-! # Regular material levels under a curvature budget -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_regular_value_of_length_bound {a b B : ℝ} (hab : a < b) (hB : 0 ≤ B)
    {l : ℝ → ℝ≥0∞} (hl : Measurable l) (hBudget : (∫⁻ u, l u) ≤ ENNReal.ofReal B)
    {P : ℝ → Prop} (hP : ∀ᵐ u ∂volume.restrict (Ioo a b), P u) :
    ∃ u ∈ Ioo a b, P u ∧ l u ≤ ENNReal.ofReal (2 * B / (b - a)) := by
  have hWidth : 0 < b - a := sub_pos.mpr hab
  have hInterval : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have hBound : (∫⁻ u in Ioo a b, l u) ≤ ENNReal.ofReal B :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hBudget
  rcases hB.eq_or_lt with rfl | hPos
  · have hz : (∫⁻ u in Ioo a b, l u) = 0 := by simpa using hBound
    have haez := (lintegral_eq_zero_iff' hl.aemeasurable).mp hz
    have : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
      intro heq
      have hv := congrArg (fun μ : Measure ℝ ↦ μ univ) heq
      have hzWidth : ENNReal.ofReal (b - a) = 0 := by
        simpa [Measure.restrict_apply_univ, hInterval] using hv
      exact (ENNReal.ofReal_pos.mpr hWidth).ne' hzWidth)
    obtain ⟨u, hu, hPu, hlu⟩ :=
      ((ae_restrict_mem measurableSet_Ioo).and (hP.and haez)).exists
    exact ⟨u, hu, hPu, by simp [hlu]⟩
  have hMul : ENNReal.ofReal (2 * B / (b - a)) * volume (Ioo a b) = ENNReal.ofReal (2 * B) := by
    rw [hInterval, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hWidth.ne']
  have hLt : (∫⁻ u in Ioo a b, l u) <
      ENNReal.ofReal (2 * B / (b - a)) * volume (Ioo a b) := by
    rw [hMul]
    exact hBound.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith))
  obtain ⟨u, hu, hPu, hlu⟩ := exists_lt_of_lintegral_lt_mul_measure_of_ae volume measurableSet_Ioo
    hLt hP
  exact ⟨u, hu, hPu, hlu.le⟩

/-- Select a regular material level with a prescribed almost-everywhere
condition on its threshold. Its arclength satisfies the same bound from
induced area and full quadratic curvature energy, including at zero energy. -/
public theorem ProperImmersedSurfaceSlice.exists_regular_level_with_arclength_le_and_ae
    (S : ProperImmersedSurfaceSlice M E) (f : M → ℝ) (hf : Measurable f)
    (hfC : ∀ i, ContDiffOn ℝ 2 (f ∘ S.inverse i) (S.charts i).target)
    {K : ℝ} (hK : 0 ≤ K)
    (hGrad : ∀ i z, z ∈ (S.charts i).target →
      ‖Huisken1990.chartGradient (S.position ∘ S.inverse i) frame (f ∘ S.inverse i) z‖ ≤
        K * Real.sqrt (S.secondFundamentalSq (S.inverse i z)))
    (y : E) (r : ℝ) {a b : ℝ} (hab : a < b)
    {Good : ℝ → Prop} (hGood : ∀ᵐ u ∂volume.restrict (Ioo a b), Good u) :
    ∃ L : RegularMaterialScalarLevel S f, L.value ∈ Ioo a b ∧ Good L.value ∧
      L.arclength (S.position ⁻¹' Metric.ball y r) ≤ ENNReal.ofReal
        (2 * K * Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y r) *
          S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a)) := by
  let B := S.position ⁻¹' Metric.ball y r
  have hB : MeasurableSet B := S.proper.continuous.measurable measurableSet_ball
  let C := {x : M | ∃ i, x ∈ (S.charts i).source ∧
    fderiv ℝ (f ∘ S.inverse i) (S.charts i x) ≠ 0}
  obtain ⟨G, e, q, levelMeasure, _, hG, hCover, hCharts, hSmooth, hTransitions, hRank,
    hArc, hSupport, hAe, hCoarea⟩ :=
    S.exists_scalar_coarea f hf hfC
  have hGrad' (x : M) : ‖G x‖ ≤ K * Real.sqrt (S.secondFundamentalSq x) := by
    obtain ⟨i, hi⟩ := S.cover x
    have hz := (S.charts i).map_source hi
    have hx : S.inverse i (S.charts i x) = x :=
      (S.inverse_eq i hz).trans ((S.charts i).left_inv hi)
    have hm := hGrad i (S.charts i x) hz
    rwa [← hG i (S.charts i x) hz, hx] at hm
  let w : M → ℝ≥0∞ := B.indicator fun _ ↦ 1
  obtain ⟨hMeas, hInt⟩ := hCoarea w (measurable_const.indicator hB)
  change (∫⁻ x, w x * ENNReal.ofReal ‖G x‖ ∂S.area) =
    ∫⁻ u : ℝ, ∫⁻ x, w x ∂levelMeasure u at hInt
  have hL (u : ℝ) : (∫⁻ x, w x ∂levelMeasure u) = levelMeasure u B := by
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul]
  simp_rw [hL] at hMeas hInt
  let Z (x : M) := Real.sqrt (S.secondFundamentalSq x)
  have hZ : Continuous Z := Real.continuous_sqrt.comp S.continuous_secondFundamentalSq
  let := S.area_compact_finite
  have hZI : IntegrableOn Z B S.area :=
    (hZ.continuousOn.integrableOn_compact'
      (S.proper.isCompact_preimage (isCompact_closedBall y r))
      (S.proper.continuous.measurable measurableSet_closedBall)).mono_set
        (preimage_mono Metric.ball_subset_closedBall)
  let Q := Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r))
  have hBound : (∫⁻ u, levelMeasure u B) ≤ ENNReal.ofReal (K * Q) := by
    rw [← hInt]
    calc
      _ ≤ ∫⁻ x, w x * ENNReal.ofReal (K * Z x) ∂S.area :=
        lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hGrad' x)) bot_le
      _ = ∫⁻ x in B, ENNReal.ofReal (K * Z x) ∂S.area := by
        have hInd : (fun x ↦ w x * ENNReal.ofReal (K * Z x)) =
            B.indicator (fun x ↦ ENNReal.ofReal (K * Z x)) := by
          funext x
          by_cases hx : x ∈ B <;> simp [w, hx]
        rw [hInd, lintegral_indicator hB]
      _ = ENNReal.ofReal (K * ∫ x in B, Z x ∂S.area) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hZI.const_mul K)
          (.of_forall fun x ↦ mul_nonneg hK (Real.sqrt_nonneg _)), integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (S.integral_sqrt_secondFundamentalSq_le_sqrt_area_mul_energy y r) hK)
  have hP : ∀ᵐ u ∂volume.restrict (Ioo a b), (f ⁻¹' {u} ⊆ C) ∧ Good u :=
    (ae_restrict_of_ae hAe).and hGood
  obtain ⟨u, hu, ⟨hReg, hGu⟩, hlu⟩ :=
    exists_regular_value_of_length_bound hab (mul_nonneg hK (Real.sqrt_nonneg _)) hMeas hBound hP
  have hLevel : (levelMeasure u).restrict (f ⁻¹' {u}) = levelMeasure u := by
    have hone : C ∩ f ⁻¹' {u} = f ⁻¹' {u} := inter_eq_right.mpr hReg
    exact hone ▸ hSupport u
  refine ⟨⟨u, e, q, levelMeasure u, hCover, hCharts, hSmooth, hTransitions, hRank, fun i ↦ hArc i u, ?_, hLevel⟩, hu, hGu, ?_⟩
  · rwa [hCover]
  · simpa only [mul_assoc] using hlu

/-- Select an actual regular level of a smooth material score with its length
on an ambient open ball bounded by the induced area and full quadratic
curvature energy on that same ball. The bound also applies at zero energy. -/
public theorem ProperImmersedSurfaceSlice.exists_regular_level_with_arclength_le
    (S : ProperImmersedSurfaceSlice M E) (f : M → ℝ) (hf : Measurable f)
    (hfC : ∀ i, ContDiffOn ℝ 2 (f ∘ S.inverse i) (S.charts i).target)
    {K : ℝ} (hK : 0 ≤ K)
    (hGrad : ∀ i z, z ∈ (S.charts i).target →
      ‖Huisken1990.chartGradient (S.position ∘ S.inverse i) frame (f ∘ S.inverse i) z‖ ≤
        K * Real.sqrt (S.secondFundamentalSq (S.inverse i z)))
    (y : E) (r : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ L : RegularMaterialScalarLevel S f, L.value ∈ Ioo a b ∧
      L.arclength (S.position ⁻¹' Metric.ball y r) ≤ ENNReal.ofReal
        (2 * K * Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y r) *
          S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a)) := by
  obtain ⟨L,hL,_,hBound⟩ :=
    S.exists_regular_level_with_arclength_le_and_ae f hf hfC hK hGrad y r hab
      (Good := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  exact ⟨L,hL,hBound⟩

end LeanGeometry.Ilmanen1995
