module

public import LeanGeometry.Ilmanen1995.MaterialSliceCurvature
public import LeanGeometry.Ilmanen1995.MaterialSliceParabolicDefect
public import LeanGeometry.Ilmanen1995.VagueCompactness
import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
import LeanGeometry.Ilmanen1995.MaterialTranslation
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The actual curvature energy measure of a regular immersed slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E]

/-- Push the material area weighted by `|A|²` to ambient position.
Weights are applied on each material sheet before overlaps are counted. -/
@[expose] public noncomputable def curvatureEnergyMeasure (S : ProperImmersedSurfaceSlice M E) :
    Measure E :=
  (S.area.withDensity fun x ↦ ENNReal.ofReal (S.secondFundamentalSq x)).map S.position

variable [OpensMeasurableSpace M] [BorelSpace E]

/-- The curvature energy measure on an ambient Borel set is the actual
material `|A|²` integral over its full preimage. -/
public theorem curvatureEnergyMeasure_apply (S : ProperImmersedSurfaceSlice M E)
    {B : Set E} (hB : MeasurableSet B) :
    S.curvatureEnergyMeasure B =
      ∫⁻ x in S.position ⁻¹' B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area := by
  have hPos := S.proper.continuous.measurable
  rw [curvatureEnergyMeasure, Measure.map_apply hPos hB, withDensity_apply _ (hPos hB)]

omit [FiniteDimensional ℝ E] in
private theorem integrableOn_continuous_of_subset_isCompact (S : ProperImmersedSurfaceSlice M E)
    {f : M → ℝ} (hf : Continuous f) {B K : Set E} (hBK : B ⊆ K) (hK : IsCompact K) :
    IntegrableOn f (S.position ⁻¹' B) S.area := by
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  exact (hf.continuousOn.integrableOn_compact' (S.proper.isCompact_preimage hK)
    (S.proper.continuous.measurable hK.measurableSet)).mono_set (preimage_mono hBK)

/-- The curvature energy measure is finite on compact ambient sets.
Properness keeps the material preimage compact, and its curvature
square is continuous there. -/
public theorem isFiniteMeasureOnCompacts_curvatureEnergyMeasure (S : ProperImmersedSurfaceSlice M E) :
    IsFiniteMeasureOnCompacts S.curvatureEnergyMeasure := by
  constructor
  intro K hK
  rw [S.curvatureEnergyMeasure_apply hK.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal (S.integrableOn_secondFundamentalSq_of_subset_isCompact
      Subset.rfl hK) (Eventually.of_forall S.secondFundamentalSq_nonneg)]
  exact ENNReal.ofReal_lt_top

/-- The actual curvature energy measure is Radon in the finite-dimensional
ambient inner product space. -/
public theorem regular_curvatureEnergyMeasure (S : ProperImmersedSurfaceSlice M E) :
    S.curvatureEnergyMeasure.Regular := by
  let : IsFiniteMeasureOnCompacts S.curvatureEnergyMeasure :=
    S.isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  infer_instance

/-- On a relatively compact ambient Borel set the real curvature energy
is exactly the integral of the actual material curvature square. -/
public theorem curvatureEnergyMeasure_real_apply_of_subset_isCompact (S : ProperImmersedSurfaceSlice M E)
    {B K : Set E} (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K) :
    S.curvatureEnergyMeasure.real B = ∫ x in S.position ⁻¹' B, S.secondFundamentalSq x ∂S.area := by
  rw [Measure.real, S.curvatureEnergyMeasure_apply hB,
    ← ofReal_integral_eq_lintegral_ofReal (S.integrableOn_secondFundamentalSq_of_subset_isCompact hBK hK)
      (Eventually.of_forall S.secondFundamentalSq_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg S.secondFundamentalSq_nonneg)]

/-- The relevant local energy on an open ambient ball uses the open
material preimage with no cutoff or normalization factor. -/
public theorem curvatureEnergyMeasure_real_ball (S : ProperImmersedSurfaceSlice M E)
    (y : E) (r : ℝ) :
    S.curvatureEnergyMeasure.real (Metric.ball y r) =
      ∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area :=
  S.curvatureEnergyMeasure_real_apply_of_subset_isCompact measurableSet_ball
    Metric.ball_subset_closedBall (isCompact_closedBall y r)

/-- An ambient cutoff weights the actual material energy before position
pushforward, preserving multiplicity at overlapped sheets. -/
public theorem curvatureEnergyMeasure_withDensity (S : ProperImmersedSurfaceSlice M E)
    (χ : E → ℝ≥0∞) (hχ : Measurable χ) :
    S.curvatureEnergyMeasure.withDensity χ =
      (S.area.withDensity
        (fun x ↦ ENNReal.ofReal (S.secondFundamentalSq x) * χ (S.position x))).map S.position := by
  have hPos := S.proper.continuous.measurable
  ext B hB
  rw [withDensity_apply _ hB, curvatureEnergyMeasure, Measure.restrict_map hPos hB,
    lintegral_map hχ hPos, Measure.map_apply hPos hB, withDensity_apply _ (hPos hB)]
  exact setLIntegral_withDensity_eq_setLIntegral_mul S.area
    S.continuous_secondFundamentalSq.measurable.ennreal_ofReal (hχ.comp hPos) (hPos hB)

omit [MeasurableSpace E] [OpensMeasurableSpace M] [BorelSpace E] in
/-- The actual square of the second fundamental form of the zoomed
material slice is multiplied by the square of the zoom scale. -/
public theorem secondFundamentalSq_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {scale : ℝ} (hScale : 0 < scale) (x : M) :
    (S.parabolicZoom y hScale).secondFundamentalSq x = scale ^ 2 * S.secondFundamentalSq x := by
  let i := (S.cover x).choose
  let z := S.charts i x
  let F := S.position ∘ S.inverse i
  have hz := (S.charts i).map_source (S.cover x).choose_spec
  have hB : (frame : Fin 2 → Plane) = ⇑basis := by
    funext j
    fin_cases j <;> simp
  have hImm : LinearIndependent ℝ
      (fun j ↦ fderiv ℝ (fun w ↦ F w - y) z (basis j)) := by
    simp only [fderiv_sub_const, ← hB]
    exact S.frameIndependent i z hz
  change chartSecondFundamentalSq (scale⁻¹ • (fun w ↦ F w - y)) basis z =
    scale ^ 2 * chartSecondFundamentalSq F basis z
  rw [chartSecondFundamentalSq_ambient_smul _ _ _ hImm (inv_ne_zero hScale.ne'), inv_inv,
    chartSecondFundamentalSq_sub_const]

/-- The actual dimension-two curvature energy is transported by parabolic
zoom without an area prefactor. The two scale factors cancel on the
material sheet before position pushforward. -/
public theorem curvatureEnergyMeasure_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {scale : ℝ} (hScale : 0 < scale) :
    (S.parabolicZoom y hScale).curvatureEnergyMeasure =
      S.curvatureEnergyMeasure.map (fun z ↦ scale⁻¹ • (z - y)) := by
  let g (z : E) := scale⁻¹ • (z - y)
  have hPos := S.proper.continuous.measurable
  have hg : Measurable g := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hA : (fun x ↦ ENNReal.ofReal ((S.parabolicZoom y hScale).secondFundamentalSq x)) =
      (fun x ↦ ENNReal.ofReal (scale ^ 2 * S.secondFundamentalSq x)) :=
    funext fun x ↦ congrArg ENNReal.ofReal (S.secondFundamentalSq_parabolicZoom y hScale x)
  change ((ENNReal.ofReal (scale⁻¹ ^ 2) • S.area).withDensity
      (fun x ↦ ENNReal.ofReal ((S.parabolicZoom y hScale).secondFundamentalSq x))).map
      (g ∘ S.position) = S.curvatureEnergyMeasure.map g
  rw [hA, withDensity_parabolicCurvatureEnergy _ _ hScale, curvatureEnergyMeasure,
    Measure.map_map hg hPos]

/-- Uniform bounds on the actual material curvature-square integral on
each centered ball give a vaguely convergent subsequence of the
corresponding curvature energy measures. The limit is Radon. -/
public theorem exists_vague_subseq_curvatureEnergyMeasure_of_uniform_ball_energy
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hBound : ∀ R > 0, ∃ C : ℝ≥0, ∀ n,
      (∫ x in (S n).position ⁻¹' Metric.ball (0 : E) R, (S n).secondFundamentalSq x ∂(S n).area) ≤ C) :
    ∃ (ν : Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).curvatureEnergyMeasure) atTop ν := by
  apply exists_vague_subseq_of_uniform_compact_mass (μ := fun n ↦ (S n).curvatureEnergyMeasure)
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨C, hC⟩ := hBound R hR
  refine ⟨C, fun n ↦ ?_⟩
  let μ := (S n).curvatureEnergyMeasure
  let : IsFiniteMeasureOnCompacts μ := (S n).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hfin : μ (Metric.ball 0 R) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      ((isCompact_closedBall (0 : E) R).measure_lt_top (μ := μ))).ne
  have hn : μ.real (Metric.ball 0 R) ≤ (C : ℝ) := by
    rw [(S n).curvatureEnergyMeasure_real_ball]
    exact hC n
  calc
    μ K ≤ μ (Metric.ball 0 R) := measure_mono hKR
    _ = ENNReal.ofReal (μ.real (Metric.ball 0 R)) := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ (C : ℝ≥0∞) := by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hn

omit [OpensMeasurableSpace M] [BorelSpace E] in
/-- Pushforward of material area weighted by the actual square of the
mean curvature vector. This is a distinct measure from the full
second fundamental form energy. -/
@[expose] public noncomputable def meanCurvatureEnergyMeasure (S : ProperImmersedSurfaceSlice M E) :
    Measure E :=
  (S.area.withDensity fun x ↦ ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2)).map S.position

/-- The mean-curvature energy measure integrates the actual material
mean-curvature square on the full preimage of each Borel set. -/
public theorem meanCurvatureEnergyMeasure_apply (S : ProperImmersedSurfaceSlice M E)
    {B : Set E} (hB : MeasurableSet B) :
    S.meanCurvatureEnergyMeasure B =
      ∫⁻ x in S.position ⁻¹' B, ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area := by
  have hPos := S.proper.continuous.measurable
  rw [meanCurvatureEnergyMeasure, Measure.map_apply hPos hB, withDensity_apply _ (hPos hB)]

/-- The actual mean-curvature energy measure agrees exactly with the
previous material integral on the open ball centered at the origin. -/
public theorem meanCurvatureEnergyMeasure_ball_origin (S : ProperImmersedSurfaceSlice M E) (R : ℝ) :
    S.meanCurvatureEnergyMeasure (Metric.ball (0 : E) R) = ENNReal.ofReal (S.meanCurvatureEnergy R) := by
  have hInt : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2)
      (S.position ⁻¹' Metric.ball (0 : E) R) S.area :=
    S.integrableOn_continuous_of_subset_isCompact (S.continuous_meanCurvature.norm.pow 2)
      Metric.ball_subset_closedBall (isCompact_closedBall (0 : E) R)
  rw [S.meanCurvatureEnergyMeasure_apply measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rfl

/-- Properness and continuity make the actual mean-curvature energy
measure finite on compact sets. -/
public theorem isFiniteMeasureOnCompacts_meanCurvatureEnergyMeasure
    (S : ProperImmersedSurfaceSlice M E) :
    IsFiniteMeasureOnCompacts S.meanCurvatureEnergyMeasure := by
  constructor
  intro K hK
  have hInt : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.position ⁻¹' K) S.area :=
    S.integrableOn_continuous_of_subset_isCompact (S.continuous_meanCurvature.norm.pow 2)
      Subset.rfl hK
  rw [S.meanCurvatureEnergyMeasure_apply hK.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- The actual mean-curvature energy measure is Radon. -/
public theorem regular_meanCurvatureEnergyMeasure (S : ProperImmersedSurfaceSlice M E) :
    S.meanCurvatureEnergyMeasure.Regular := by
  let : IsFiniteMeasureOnCompacts S.meanCurvatureEnergyMeasure :=
    S.isFiniteMeasureOnCompacts_meanCurvatureEnergyMeasure
  infer_instance

/-- The pointwise surface estimate `|H|² ≤ 2 |A|²` passes to the two
actual ambient curvature energy measures, including at overlaps. -/
public theorem meanCurvatureEnergyMeasure_le_two_curvatureEnergyMeasure
    (S : ProperImmersedSurfaceSlice M E) :
    S.meanCurvatureEnergyMeasure ≤ (2 : ℝ≥0∞) • S.curvatureEnergyMeasure := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [S.meanCurvatureEnergyMeasure_apply hB, smul_apply, S.curvatureEnergyMeasure_apply hB,
    smul_eq_mul, ← lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono
  intro x
  obtain ⟨i, hix⟩ := S.cover x
  have h : ‖S.meanCurvature x‖ ^ 2 ≤ 2 * S.secondFundamentalSq x :=
    (S.secondFundamentalSq_eq_chart hix).symm ▸ S.norm_meanCurvature_sq_le_two_chartSecondFundamentalSq hix
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal h

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
