module

public import LeanGeometry.Ilmanen1995.MaterialSliceParabolicDefect
public import LeanGeometry.Ilmanen1995.RadonStaticShrinkerLimit
public import LeanGeometry.Ilmanen1995.NormalizedAreaLimit

/-! # Static normalization of the selected slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace ProperImmersedSurfaceSlice

omit [FiniteDimensional ℝ E] in
/-- Projecting the true area of a spatially zoomed slice is the
two-dimensional zoom of its original position measure. -/
public theorem area_map_parabolicZoom [OpensMeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale) :
    (S.parabolicZoom y hScale).area.map (S.parabolicZoom y hScale).position =
      parabolicAreaRescale y scale (S.area.map S.position) := by
  have hF : Measurable (fun q : ℝ × M ↦ S.position q.2) :=
    S.proper.continuous.measurable.comp measurable_snd
  exact map_parabolicMaterialPosition y 0 scale 0 (fun q ↦ S.position q.2) hF (fun _ ↦ S.area)

/-- At the unit shrinker time, a normalizing dilation preserves the
unweighted squared-defect integral after moving the ball radius.
The powers of spatial area and curvature cancel in dimension two. -/
public theorem defectLIntegral_normalizeRemainingTime
    (S : ProperImmersedSurfaceSlice M E) {τ : ℝ} (hτ : 0 < τ) (R : ℝ) :
    (S.parabolicZoom 0 (Real.sqrt_pos.mpr hτ)).defectLIntegral 1 R =
      S.defectLIntegral τ (Real.sqrt τ * R) := by
  let a := Real.sqrt τ
  have ha : 0 < a := Real.sqrt_pos.mpr hτ
  let S' := S.parabolicZoom 0 ha
  have hScale : a⁻¹ ^ 2 * τ = 1 := by
    rw [inv_pow, Real.sq_sqrt hτ.le, inv_mul_cancel₀ hτ.ne']
  have hRes (x : M) : S'.residual 1 x = a • S.residual τ x := by
    obtain ⟨i,hi⟩ := S.cover x
    let z := S.charts i x
    have hz : z ∈ (S.charts i).target := (S.charts i).map_source hi
    have hix : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hi)
    rw [← hix, show S.inverse i z = S'.inverse i z from rfl]
    rw [S'.residual_eq_chart 1 hz]
    change chartShrinkerResidual 1 (S'.position ∘ S.inverse i) frame 0 z =
      a • S.residual τ (S.inverse i z)
    rw [S.residual_eq_chart _ hz]
    have hG : S'.position ∘ S.inverse i = a⁻¹ • (S.position ∘ S.inverse i) := by
      ext w
      change a⁻¹ • (S.position (S.inverse i w) - 0) = a⁻¹ • S.position (S.inverse i w)
      rw [sub_zero]
    rw [hG]
    have h := chartShrinkerResidual_dilate τ (S.position ∘ S.inverse i) frame 0 z
      (S.frameIndependent i z hz) (inv_ne_zero ha.ne')
    simpa only [hScale,smul_zero,inv_inv] using h
  have hBall : S'.preimageBall R = S.preimageBall (a*R) := by
    ext x
    change a⁻¹ • (S.position x - 0) ∈ Metric.ball 0 R ↔ S.position x ∈ Metric.ball 0 (a*R)
    rw [sub_zero]
    simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      inv_mul_lt_iff₀ ha]
  change S'.defectLIntegral 1 R = S.defectLIntegral τ (a*R)
  unfold defectLIntegral
  rw [hBall, show S'.area = ENNReal.ofReal (a⁻¹^2) • S.area from rfl,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  simp_rw [hRes,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow,ENNReal.ofReal_mul (sq_nonneg a)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg a⁻¹),← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,
    ENNReal.ofReal_one,one_mul]

end ProperImmersedSurfaceSlice

/-- Local defect convergence survives normalization to the unit shrinker
time. Every fixed-radius ball is moved by its actual scale factor. -/
public theorem tendsto_normalized_defectLIntegral
    (S : ℕ → ProperImmersedSurfaceSlice M E) (τ : ℕ → ℝ) (hpos : ∀ j, 0 < τ j)
    (hτ : Tendsto τ atTop (𝓝 1))
    (hDefect : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral (τ j) R) atTop (𝓝 0)) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun j ↦ ((S j).parabolicZoom 0
      (Real.sqrt_pos.mpr (hpos j))).defectLIntegral 1 R) atTop (𝓝 0) := by
  let S' (j : ℕ) := (S j).parabolicZoom 0 (Real.sqrt_pos.mpr (hpos j))
  change Tendsto (fun j ↦ (S' j).defectLIntegral 1 R) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hDefect (2*R) (by positivity))
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hτ.eventually (eventually_lt_nhds (show (1:ℝ)<4 by norm_num))] with j hj
  rw [show (S' j).defectLIntegral 1 R = _ from (S j).defectLIntegral_normalizeRemainingTime (hpos j) R]
  have hs : Real.sqrt (τ j) ≤ 2 := (Real.sqrt_le_sqrt hj.le).trans (by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2:ℝ))])
  unfold ProperImmersedSurfaceSlice.defectLIntegral ProperImmersedSurfaceSlice.preimageBall
  have hsub : (S j).position ⁻¹' Metric.ball 0 (Real.sqrt (τ j)*R) ⊆
      (S j).position ⁻¹' Metric.ball 0 (2*R) :=
    preimage_mono (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hs hR.le))
  exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

variable [T2Space M] [SecondCountableTopology M] [IsManifold mod ∞ M] [BorelSpace M]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Low-defect slices at varying negative times, with normalized area
converging to the canonical weight, have a weak static Radon varifold
limit of the same weight after spatial normalization. -/
public theorem exists_radon_weakStaticSurfaceShrinker_of_normalized_low_defect_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E) (τ : ℕ → ℝ) (hpos : ∀ j, 0 < τ j)
    (ν : Measure E) (hν : ν.Regular)
    (hMass : VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
      (fun _ ↦ (S j).area.map (S j).position) (-τ j)) atTop ν)
    (hτ : Tendsto τ atTop (𝓝 1))
    (hDefect : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral (τ j) R) atTop (𝓝 0)) :
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (φ : ℕ → ℕ), StrictMono φ ∧ W.Regular ∧
      VagueMeasureTendsto (fun j ↦ ((S (φ j)).parabolicZoom 0
        (Real.sqrt_pos.mpr (hpos (φ j)))).varifold) atTop W ∧
      surfaceVarifoldMass W = ν ∧ IsWeakStaticSurfaceShrinker W := by
  let S' (j : ℕ) := (S j).parabolicZoom 0 (Real.sqrt_pos.mpr (hpos j))
  have hm (j : ℕ) : (S' j).area.map (S' j).position =
      normalizedNegativeArea (fun _ ↦ (S j).area.map (S j).position) (-τ j) := by
    rw [show (S' j).area.map (S' j).position = _ from
      (S j).area_map_parabolicZoom 0 (Real.sqrt_pos.mpr (hpos j))]
    simp only [normalizedNegativeArea,neg_neg]
  have he := tendsto_normalized_defectLIntegral S τ hpos hτ hDefect
  apply exists_radon_weakStaticSurfaceShrinker_of_low_defect_slices S' (fun _ ↦ 1) ν hν
    ?_ tendsto_const_nhds he
  simpa only [hm] using hMass

end LeanGeometry.Ilmanen1995
