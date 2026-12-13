module

public import LeanGeometry.Ilmanen1995.NormalizedFlowCoordinates

/-! # Moving-time limits from normalized energy oscillation -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-- A uniform square-root energy bound forces the difference between two
moving observations in the same window to tend to zero. Only eventual
membership in the window and eventual validity of the estimate are used. -/
public theorem tendsto_sub_zero_of_uniform_energy_oscillation
    {ι T : Type*} {l : Filter ι} {W : Set T}
    {g : ι → T → ℝ} {u v : ι → T} {energy : ι → ℝ} {A M B : ℝ}
    (hEnergy : Tendsto energy l (𝓝 0))
    (hu : ∀ᶠ i in l, u i ∈ W) (hv : ∀ᶠ i in l, v i ∈ W)
    (hOsc : ∀ᶠ i in l, ∀ s ∈ W, ∀ t ∈ W,
      |g i s - g i t| ≤ A * Real.sqrt (M * energy i) + B * energy i) :
    Tendsto (fun i ↦ g i (u i) - g i (v i)) l (𝓝 0) := by
  have hM : Tendsto (fun i ↦ M * energy i) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hEnergy
  have hS : Tendsto (fun i ↦ Real.sqrt (M * energy i)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hM.sqrt
  have hb : Tendsto (fun i ↦ A * Real.sqrt (M * energy i) + B * energy i) l (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x := A)).mul hS).add ((tendsto_const_nhds (x := B)).mul hEnergy)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hu,hv,hOsc] with i hui hvi hi
  simpa only [Real.norm_eq_abs] using hi (u i) hui (v i) hvi

/-- The same moving-observation estimate when the cylinder energy is a
nonnegative Lebesgue integral and its bound uses the real representative. -/
public theorem tendsto_sub_zero_of_uniform_lintegral_energy_oscillation
    {ι T : Type*} {l : Filter ι} {W : Set T}
    {g : ι → T → ℝ} {u v : ι → T} {energy : ι → ℝ≥0∞} {A M B : ℝ}
    (hEnergy : Tendsto energy l (𝓝 0))
    (hu : ∀ᶠ i in l, u i ∈ W) (hv : ∀ᶠ i in l, v i ∈ W)
    (hOsc : ∀ᶠ i in l, ∀ s ∈ W, ∀ t ∈ W,
      |g i s - g i t| ≤ A * Real.sqrt (M * (energy i).toReal) + B * (energy i).toReal) :
    Tendsto (fun i ↦ g i (u i) - g i (v i)) l (𝓝 0) := by
  have hReal : Tendsto (fun i ↦ (energy i).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hEnergy
  exact tendsto_sub_zero_of_uniform_energy_oscillation hReal hu hv hOsc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A compact logarithmic-time window containing the reference time
controls the normalized area at moving negative physical times.
The signed smooth test may choose its own energy and fixed constants. -/
public theorem vagueMeasureTendsto_normalizedNegativeArea_moving_of_energy_oscillation
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    (μi : ι → ℝ → Measure E) (t : ι → ℝ) {ν : Measure E} (a b : ℝ)
    (hZero : (0 : ℝ) ∈ Icc a b)
    (hClock : ∀ᶠ i in l, t i < 0 ∧ normalizedFlowClock (t i) ∈ Icc a b)
    (hRef : VagueMeasureTendsto (fun i ↦ μi i (-1)) l ν)
    (hMass : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0,
      (∀ᶠ i in l, normalizedNegativeArea (μi i) (t i) K ≤ C) ∧ ν K ≤ C)
    (hOsc : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∃ (A M B : ℝ) (energy : ι → ℝ≥0∞), Tendsto energy l (𝓝 0) ∧
        ∀ᶠ i in l, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
          |(∫ x, f x ∂(normalizedNegativeArea (μi i) (normalizedFlowTime u))) -
            (∫ x, f x ∂(normalizedNegativeArea (μi i) (normalizedFlowTime v)))| ≤
            A * Real.sqrt (M * (energy i).toReal) + B * (energy i).toReal) :
    VagueMeasureTendsto (fun i ↦ normalizedNegativeArea (μi i) (t i)) l ν := by
  refine vagueMeasureTendsto_normalizedNegativeArea_moving μi t hRef hMass ?_
  intro f hf hfs
  obtain ⟨A,M,B,energy,hEnergy,hBounds⟩ := hOsc f hf hfs
  let g (i : ι) (u : ℝ) := ∫ x, f x ∂(normalizedNegativeArea (μi i) (normalizedFlowTime u))
  have hT := tendsto_sub_zero_of_uniform_lintegral_energy_oscillation
    (g := g) (u := fun i ↦ normalizedFlowClock (t i)) (v := fun _ ↦ 0)
    hEnergy (hClock.mono fun _ hi ↦ hi.2) (Eventually.of_forall fun _ ↦ hZero) hBounds
  refine hT.congr' ?_
  filter_upwards [hClock] with i hi
  simp only [g,normalizedFlowTime_clock hi.1,normalizedFlowTime_zero,normalizedNegativeArea_neg_one]

/-- For convergent original negative-time slices, vanishing energy
oscillation on every compact clock window gives the exact dilation law
from the reference slice at time `-1`. -/
public theorem eq_dilateAreaMeasure_of_normalized_energy_oscillation
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} [l.NeBot]
    (μi : ι → ℝ → Measure E) (ν : ℝ → Measure E)
    (hRegular : ∀ t < 0, (ν t).Regular)
    (hOriginal : ∀ t < 0, VagueMeasureTendsto (fun i ↦ μi i t) l (ν t))
    (hMass : ∀ t < 0, ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0,
      (∀ᶠ i in l, normalizedNegativeArea (μi i) t K ≤ C) ∧ ν (-1) K ≤ C)
    (hOsc : ∀ a b : ℝ, (0 : ℝ) ∈ Icc a b →
      ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∃ (A M B : ℝ) (energy : ι → ℝ≥0∞), Tendsto energy l (𝓝 0) ∧
        ∀ᶠ i in l, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
          |(∫ x, f x ∂(normalizedNegativeArea (μi i) (normalizedFlowTime u))) -
            (∫ x, f x ∂(normalizedNegativeArea (μi i) (normalizedFlowTime v)))| ≤
            A * Real.sqrt (M * (energy i).toReal) + B * (energy i).toReal) :
    ∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) := by
  refine eq_dilateAreaMeasure_of_normalizedNegativeArea_limit μi ν hRegular hOriginal ?_
  intro t ht
  let a := min 0 (normalizedFlowClock t)
  let b := max 0 (normalizedFlowClock t)
  have hZero : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _,le_max_left _ _⟩
  have hClock : ∀ᶠ _ : ι in l, t < 0 ∧ normalizedFlowClock t ∈ Icc a b :=
    Eventually.of_forall fun _ ↦ ⟨ht,min_le_right _ _,le_max_right _ _⟩
  exact vagueMeasureTendsto_normalizedNegativeArea_moving_of_energy_oscillation μi (fun _ ↦ t) a b
    hZero hClock (hOriginal (-1) (by norm_num)) (hMass t ht) (hOsc a b hZero)

/-- Quadratic open-ball area bounds at all centers retain their coefficient
under the two-dimensional parabolic area normalization. -/
public theorem parabolicAreaRescale_ball_le_of_quadratic_bound
    (y x : E) {a : ℝ} (ha : 0 < a) {μ : Measure E} {D : ℝ}
    (hμ : ∀ z : E, ∀ q > 0, μ (Metric.ball z q) ≤ ENNReal.ofReal (D * q ^ 2))
    {r : ℝ} (hr : 0 < r) :
    parabolicAreaRescale y a μ (Metric.ball x r) ≤ ENNReal.ofReal (D * r ^ 2) := by
  rw [parabolicAreaRescale_ball y x ha]
  calc
    _ ≤ ENNReal.ofReal (a⁻¹ ^ 2) * ENNReal.ofReal (D * (a * r) ^ 2) :=
      mul_le_mul_right (hμ _ _ (mul_pos ha hr)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [ha.ne']

/-- The actual logarithmically normalized area has the same all-center
quadratic bound as its source slice. -/
public theorem normalizedNegativeArea_ball_le_of_quadratic_bound
    (μ : ℝ → Measure E) {t : ℝ} (ht : t < 0) {D : ℝ}
    (hμ : ∀ z : E, ∀ q > 0, μ t (Metric.ball z q) ≤ ENNReal.ofReal (D * q ^ 2))
    (x : E) {r : ℝ} (hr : 0 < r) :
    normalizedNegativeArea μ t (Metric.ball x r) ≤ ENNReal.ofReal (D * r ^ 2) :=
  parabolicAreaRescale_ball_le_of_quadratic_bound 0 x (Real.sqrt_pos.mpr (neg_pos.mpr ht)) hμ hr

/-- A signed ambient test of the normalized area is its actual material
integral under the normalized area kernel. -/
public theorem integral_normalizedNegativeArea_eq_normalized_material
    {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Kernel ℝ X) [IsSFiniteKernel μ]
    (F : ℝ × X → Y) (hF : Measurable F) (f : Y → ℝ) (hf : Measurable f) (u : ℝ) :
    (∫ y, f y ∂(normalizedNegativeArea (fun t ↦ (μ t).map (fun p ↦ F (t,p)))
      (normalizedFlowTime u))) =
      ∫ p, f (normalizedFlowPosition F (u,p)) ∂(normalizedFlowKernel μ u) := by
  have hSlice : Measurable (fun p ↦ normalizedFlowPosition F (u,p)) := by
    have hScale : Measurable (fun y : Y ↦ normalizedFlowFactor u • y) :=
      (continuous_const.smul continuous_id).measurable
    have hReindex : Measurable (fun p : X ↦ (normalizedFlowTime u,p)) :=
      measurable_const.prodMk measurable_id
    exact hScale.comp (hF.comp hReindex)
  rw [← map_normalizedFlowKernel μ F hF u]
  exact integral_map hSlice.aemeasurable hf.aestronglyMeasurable

end LeanGeometry.Ilmanen1995
