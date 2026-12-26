module

public import LeanGeometry.Ilmanen1995.LocalWeakShrinkerMonotonicity
public import LeanGeometry.Ilmanen1995.PositiveSurfaceDirections
import all LeanGeometry.Ilmanen1995.MovingCenterDensity
import all LeanGeometry.Ilmanen1995.MovingBallRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving-center single-plane limits for local weak static shrinkers -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Rescaled first-variation drift identity when the unrescaled test window
lies inside the open region `U`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.firstVariation_spatialRescale_eq_drift
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U)
    (y : E) {r R : ℝ} (hr : 0 < r) {Y : E → E} (hY : ContDiff ℝ 1 Y)
    (hYS : tsupport Y ⊆ Metric.ball 0 R) (hSub : Metric.ball y (r * R) ⊆ U) :
    surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y r W) Y =
      ∫ q, ⟪weakStaticSpatialRescaleDrift y r q, Y q.1⟫_ℝ ∂parabolicSurfaceVarifoldRescale y r W := by
  let A (x : E) := r⁻¹ • (x - y)
  let Q (q : SurfaceVarifoldPoint E) : SurfaceVarifoldPoint E := (A q.1, q.2)
  let Y₀ := Y ∘ A
  have hYc : HasCompactSupport Y :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport Y)
      (hYS.trans Metric.ball_subset_closedBall)
  let K := (fun v : E ↦ y + r • v) '' tsupport Y
  have hK : IsCompact K := hYc.image (continuous_const.add (continuous_const.smul continuous_id))
  have hY₀zero (x : E) (hx : x ∉ K) : Y₀ x = 0 := by
    apply notMem_support.mp
    intro hs
    apply hx
    refine ⟨A x, subset_tsupport Y hs, ?_⟩
    dsimp [A]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hY₀supp_K : tsupport Y₀ ⊆ K :=
    closure_minimal (fun x hx ↦ by by_contra h; exact hx (hY₀zero x h)) hK.isClosed
  have hKU : K ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    apply hSub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_zero_right] using hYS hv) hr
  have hY₀ : ContDiff ℝ 1 Y₀ := hY.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hY₀c : HasCompactSupport Y₀ := hK.of_isClosed_subset (isClosed_tsupport Y₀) hY₀supp_K
  have hA : Continuous A := continuous_const.smul (continuous_id.sub continuous_const)
  have hQ : Measurable Q := ((hA.comp continuous_fst).prodMk continuous_snd).measurable
  have hBack : Continuous (fun q : SurfaceVarifoldPoint E ↦ (y + r • q.1, q.2)) :=
    (continuous_const.add (continuous_const.smul continuous_fst)).prodMk continuous_snd
  have hN : Continuous (weakStaticSpatialRescaleDrift y r) :=
    (continuous_surfaceVarifoldNormalPosition.comp hBack).const_smul _
  have hDot : Continuous (fun q : SurfaceVarifoldPoint E ↦
      ⟪weakStaticSpatialRescaleDrift y r q, Y q.1⟫_ℝ) :=
    hN.inner (hY.continuous.comp continuous_fst)
  rw [surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale y r W hY]
  change r⁻¹ * surfaceVarifoldFirstVariation W Y₀ = _
  rw [hW.2 Y₀ hY₀ hY₀c (hY₀supp_K.trans hKU)]
  change r⁻¹ * ((1 / 2 : ℝ) * ∫ q, surfaceVarifoldDriftTest Y₀ q ∂W) =
    ∫ q, ⟪weakStaticSpatialRescaleDrift y r q, Y q.1⟫_ℝ ∂(ENNReal.ofReal (r⁻¹ ^ 2) • W.map Q)
  rw [integral_smul_measure, integral_map hQ.aemeasurable hDot.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hPos : y + r • A q.1 = q.1 := by
    change y + r • (r⁻¹ • (q.1 - y)) = q.1
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_comm, sub_add_cancel]
  change r⁻¹ * ((1 / 2 : ℝ) * ⟪surfaceVarifoldNormalPosition q, Y (A q.1)⟫_ℝ) =
    r⁻¹ ^ 2 * ⟪(r / 2) • surfaceVarifoldNormalPosition (y + r • A q.1, q.2), Y (A q.1)⟫_ℝ
  rw [hPos, real_inner_smul_left]
  field_simp [hr.ne']

/-- First-variation bound for a spatially rescaled local weak static shrinker. -/
public theorem IsWeakStaticSurfaceShrinkerOn.abs_firstVariation_spatialRescale_le
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) (y : E) {r : ℝ} (hr : 0 < r)
    {Y : E → E} (hY : ContDiff ℝ 1 Y)
    {R B : ℝ} (hYS : tsupport Y ⊆ Metric.ball 0 R)
    (hSub : Metric.ball y (r * R) ⊆ U)
    (hB : ∀ x ∈ Metric.ball (0 : E) R, ‖Y x‖ ≤ B) :
    |surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y r W) Y| ≤
      ((r / 2) * (‖y‖ + r * R) * B) *
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale y r W)).real (Metric.ball 0 R) := by
  let := hW.1
  let V := parabolicSurfaceVarifoldRescale y r W
  let U' := (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.ball 0 R
  let f (q : SurfaceVarifoldPoint E) := ⟪weakStaticSpatialRescaleDrift y r q, Y q.1⟫_ℝ
  let C := (r / 2) * (‖y‖ + r * R) * B
  let _ : IsFiniteMeasureOnCompacts V := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale y hr W
  have hU' : MeasurableSet U' := measurable_fst measurableSet_ball
  have hK : IsCompact ((Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.closedBall 0 R) :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall (0 : E) R)
  have hFin : V U' ≠ ⊤ :=
    ((measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt hK.measure_lt_top).ne
  have hOut (q : SurfaceVarifoldPoint E) (hq : q ∉ U') : f q = 0 := by
    have h0 : Y q.1 = 0 := notMem_support.mp fun hn ↦ hq (hYS (subset_tsupport _ hn))
    simp only [f, h0, inner_zero_right]
  have hBd (q : SurfaceVarifoldPoint E) (hq : q ∈ U') : ‖f q‖ ≤ C := by
    have hx : ‖q.1‖ < R := by simpa only [U', mem_preimage, Metric.mem_ball, dist_zero_right] using hq
    have hNorm : ‖y + r • q.1‖ ≤ ‖y‖ + r * R := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hx.le hr.le
    have hD : ‖weakStaticSpatialRescaleDrift y r q‖ ≤ (r / 2) * (‖y‖ + r * R) := by
      rw [weakStaticSpatialRescaleDrift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (half_pos hr).le]
      exact mul_le_mul_of_nonneg_left
        ((norm_surfaceVarifoldNormalPosition_le (y + r • q.1, q.2)).trans hNorm) (half_pos hr).le
    change ‖⟪weakStaticSpatialRescaleDrift y r q, Y q.1⟫_ℝ‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hD (hB q.1 hq) (norm_nonneg _) (hD.trans' (norm_nonneg _)))
  rw [hW.firstVariation_spatialRescale_eq_drift y hr hY hYS hSub]
  change |∫ q, f q ∂V| ≤ C * (surfaceVarifoldMass V).real (Metric.ball 0 R)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOut, ← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le (f := f)
    (integrableOn_const hFin : Integrable (fun _ ↦ C) (V.restrict U'))
    ((ae_restrict_mem hU').mono hBd)
  rw [integral_const, smul_eq_mul, mul_comm ((V.restrict U').real univ)] at hh
  have hMass : (V.restrict U').real univ = (surfaceVarifoldMass V).real (Metric.ball 0 R) := by
    rw [Measure.real, Measure.restrict_apply_univ, surfaceVarifoldMass, Measure.real,
      Measure.map_apply measurable_fst measurableSet_ball]
  simpa only [hMass] using hh

/-- Any moving-center blow-up limit around an interior point `x` of `U` is a
stationary surface varifold. -/
public theorem IsWeakStaticSurfaceShrinkerOn.stationary_of_moving_limit
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    {p : ℕ → E} {r : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)}
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p i) (r i) W) atTop V) :
    IsStationarySurfaceVarifold V := by
  let := h.1
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  intro Y hY hYc
  obtain ⟨R, hR, hYS⟩ := hYc.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨B, hB⟩ := hYc.exists_bound_of_continuousOn hY.continuous.continuousOn
  have hB' (z : E) (_ : z ∈ Metric.ball 0 R) : ‖Y z‖ ≤ max B 0 := by
    by_cases hz' : z ∈ tsupport Y
    · exact (hB z hz').trans (le_max_left ..)
    have h0 : Y z = 0 := notMem_support.mp fun hn ↦ hz' (subset_tsupport _ hn)
    rw [h0, norm_zero]
    exact le_max_right ..
  let μ (i : ℕ) := surfaceVarifoldMass (parabolicSurfaceVarifoldRescale (p i) (r i) W)
  let (i : ℕ) : IsFiniteMeasureOnCompacts (μ i) := by
    let := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale (p i) (hr i) W
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨A, hA⟩ := (show VagueMeasureTendsto μ atTop (surfaceVarifoldMass V)
    from hv.surfaceVarifoldMass).exists_uniform_compact_mass (isCompact_closedBall 0 R) 0
  have ht : Tendsto (fun i ↦ ((r i / 2) * (‖p i‖ + r i * R) * max B 0) * (A : ℝ)) atTop (𝓝 0) := by
    simpa using (((hz.div_const (2 : ℝ)).mul (hp.norm.add (hz.mul_const R))).mul_const
      (max B 0)).mul_const (A : ℝ)
  have hR0 : Tendsto (fun i ↦ r i * R) atTop (𝓝 0) := by simpa using hz.mul_const R
  apply tendsto_nhds_unique (hv.firstVariation hY hYc)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Metric.tendsto_nhds.mp hp (δ / 2) (half_pos hδ),
    hR0.eventually_lt_const (half_pos hδ)] with i hpi hri
  have hi := hr i
  have hSub : Metric.ball (p i) (r i * R) ⊆ U := by
    intro z hz'
    apply hδU
    rw [Metric.mem_ball] at hz' ⊢
    linarith [dist_triangle z (p i) x]
  have ha : (μ i).real (Metric.ball 0 R) ≤ (A : ℝ) :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top
      ((measure_mono Metric.ball_subset_closedBall).trans (hA i))).trans_eq (ENNReal.coe_toReal A)
  simp only [Real.norm_eq_abs]
  exact (h.abs_firstVariation_spatialRescale_le (p i) hi hY hYS hSub hB').trans
    (mul_le_mul_of_nonneg_left ha (by positivity))

/-- Moving-center lower disk mass bound when the support density near `x` is
locally constant and equal to `d`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.lower_bound_at_moving_centers
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    {p : ℕ → E} {r : ℕ → ℝ} {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)) atTop ν)
    {d : ℝ}
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    {z : ℕ → E} {y : E} (ht : Tendsto z atTop (𝓝 y))
    (hs : ∀ i, z i ∈ (parabolicAreaRescale (p i) (r i) (surfaceVarifoldMass W)).support) :
    ∀ R : ℝ, 0 < R → d ≤ ν.real (Metric.ball y R) / (Real.pi * R ^ 2) := by
  let := hW.1
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (i : ℕ) : IsFiniteMeasureOnCompacts (parabolicAreaRescale (p i) (r i) μ) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ := min (δ / 2) 1
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ) zero_lt_one
  have hr₀1 : r₀ ≤ 1 := min_le_right _ _
  let q (i : ℕ) := p i + r i • z i
  have hq : Tendsto q atTop (𝓝 x) := by simpa [q] using hp.add (hz.smul ht)
  have hqs (i : ℕ) : q i ∈ μ.support :=
    (mem_support_parabolicAreaRescale_iff _ _ _ (hr i)).mp (hs i)
  apply disk_bound_limit hv ht
  intro s hs'
  let k (i : ℕ) := Real.exp (((‖q i‖ + 1) / 2) * (r i * s))
  have hk : Tendsto k atTop (𝓝 1) := by
    simpa [k] using (((hq.norm.add_const 1).div_const 2).mul (hz.mul_const s)).rexp
  refine ⟨fun i ↦ d * (Real.pi * s ^ 2) / k i, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := d * (Real.pi * s ^ 2))).div hk one_ne_zero
    rw [div_one] at h
    exact h
  have h0 : Tendsto (fun i ↦ r i * s) atTop (𝓝 0) := by simpa using hz.mul_const s
  filter_upwards [hq.eventually hden, Metric.tendsto_nhds.mp hq (δ / 2) (half_pos hδ),
    h0.eventually_lt_const hr₀] with i hi hqi hi'
  have hr' := hr i
  have hki : 0 < k i := Real.exp_pos _
  have hSub : Metric.ball (q i) r₀ ⊆ U := by
    intro w hw
    apply hδU
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w (q i) x, (min_le_left (δ / 2) 1 : r₀ ≤ δ / 2)]
  have h := hW.density_le_corrected_ratio hSub hr₀1 (hi (hqs i)) ⟨mul_pos hr' hs', hi'⟩
  rw [measureReal_def, parabolicAreaRescale_ball _ _ hr', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  change _ ≤ (r i)⁻¹ ^ 2 * μ.real (Metric.ball (q i) (r i * s))
  rw [div_le_iff₀ hki]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.pi * s ^ 2)).trans_eq ?_
  change k i * (μ.real (Metric.ball (q i) (r i * s)) / (Real.pi * (r i * s) ^ 2)) * _ = _
  field_simp

/-- Local Hausdorff convergence of rescaled supports under locally constant
positive density `d > 0` near `x ∈ U`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.tendstoLocallyHausdorff_spatial
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    {p : ℕ → E} {r : ℕ → ℝ} {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)) atTop ν) :
    TendstoLocallyHausdorff (fun i ↦ (parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)).support) ν.support := by
  let := hW.1
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (i : ℕ) : IsFiniteMeasureOnCompacts
      (parabolicAreaRescale (p i) (r i) (surfaceVarifoldMass W)) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  apply hv.tendstoLocallyHausdorff
  intro φ hφ z hs y ht
  have h := hW.lower_bound_at_moving_centers hU (hp.comp hφ) (r := r ∘ φ)
    (fun _ ↦ hr _) (hz.comp hφ) (hv.comp hφ) hden ht hs
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro R hR
  by_contra! hn
  have he : ν (Metric.ball y R) = 0 := nonpos_iff_eq_zero.mp hn
  have hl := h R hR
  rw [measureReal_def, he, ENNReal.toReal_zero, zero_div] at hl
  exact hd.not_ge hl

/-- Lower density bound about every point of the limiting support `ν.support`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.lower_bound_on_spatial_limit
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    {p : ℕ → E} {r : ℕ → ℝ} {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)) atTop ν)
    {d : ℝ}
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    ∀ y ∈ ν.support, ∀ R : ℝ, 0 < R →
      d ≤ ν.real (Metric.ball y R) / (Real.pi * R ^ 2) := by
  let := hW.1
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (i : ℕ) : IsFiniteMeasureOnCompacts
      (parabolicAreaRescale (p i) (r i) (surfaceVarifoldMass W)) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  intro y hy
  obtain ⟨s, _, hs, h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose φ hφ z hz' hsup using fun j ↦
    (eventually_ge_atTop j |>.and (hv.eventually_support_meets_ball hy (hs j))).exists
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht : Tendsto z atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.mpr (tendsto_const_nhds.squeeze h0
      (fun _ ↦ dist_nonneg) (fun j ↦ (Metric.mem_ball.mp (hz' j)).le))
  exact hW.lower_bound_at_moving_centers hU (hp.comp hφ') (r := r ∘ φ)
    (fun _ ↦ hr _) (hz.comp hφ') (hv.comp hφ') hden ht hsup

/-- Joint convergence of ball ratios near `x` when the density on the support is
locally constant. -/
public theorem IsWeakStaticSurfaceShrinkerOn.tendsto_ratio_of_constant_density
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support) {d : ℝ}
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun z : E × ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball z.1 z.2) /
      (Real.pi * z.2 ^ 2)) (𝓝[(surfaceVarifoldMass W).support] x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 d) := by
  let μ := surfaceVarifoldMass W
  let l := 𝓝[μ.support] x ×ˢ 𝓝[>] (0 : ℝ)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ := min (δ / 2) 1
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ) zero_lt_one
  have hr₀1 : r₀ ≤ 1 := min_le_right _ _
  have h1 : Tendsto Prod.fst l (𝓝 x) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto Prod.snd l (𝓝 (0 : ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun z : E × ℝ ↦ Real.exp (((‖z.1‖ + 1) / 2) * z.2)) l (𝓝 1) := by
    simpa using (((h1.norm.add_const 1).div_const 2).mul h2).rexp
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦
    (h1.prodMk tendsto_snd).eventually (h.eventually_ratio_lt hU (hden.self_of_nhds hx) hb)⟩
  have ht' := (tendsto_const_nhds (x := d)).div ht one_ne_zero
  rw [div_one] at ht'
  filter_upwards [ht'.eventually_const_lt hb, h1.eventually hden,
    h1.eventually (Metric.ball_mem_nhds x (half_pos hδ)),
    tendsto_fst.eventually (eventually_mem_set.mpr (self_mem_nhdsWithin (s := μ.support))),
    tendsto_snd.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr₀))]
    with ⟨y, r⟩ hbr hdy hyball hy hr
  have hyball' : dist y x < δ / 2 := hyball
  have hSub : Metric.ball y r₀ ⊆ U := by
    intro w hw
    apply hδU
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w y x, (min_le_left (δ / 2) 1 : r₀ ≤ δ / 2)]
  exact hbr.trans_le ((div_le_iff₀' (Real.exp_pos _)).mpr
    (h.density_le_corrected_ratio hSub hr₀1 (hdy hy) hr))

/-- Upper disk mass bound in any moving-center blow-up limit around `x ∈ U`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.ball_le_of_moving_limit
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x) {d : ℝ}
    (hd : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x s) /
      (Real.pi * s ^ 2)) (𝓝[>] 0) (𝓝 d))
    {p : ℕ → E} {r : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {ν : Measure E} [ν.Regular]
    (hv : VagueMeasureTendsto (fun j ↦ parabolicAreaRescale (p j) (r j)
      (surfaceVarifoldMass W)) atTop ν) (y : E) {R : ℝ} (hR : 0 < R) :
    ν (Metric.ball y R) ≤ ENNReal.ofReal ((Real.pi * R ^ 2) * d) := by
  let := h.1
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have ht : Tendsto (fun i ↦ r i * R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hz.mul_const R, Eventually.of_forall fun i ↦ mul_pos (hr i) hR⟩
  have hq : Tendsto (fun i ↦ p i + r i • y) atTop (𝓝 x) := by
    simpa using hp.add (hz.smul (tendsto_const_nhds (x := y)))
  have hb : Tendsto (fun b ↦ ENNReal.ofReal ((Real.pi * R ^ 2) * b)) (𝓝[>] d)
      (𝓝 (ENNReal.ofReal ((Real.pi * R ^ 2) * d))) :=
    ENNReal.tendsto_ofReal ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _)
  refine ge_of_tendsto hb ?_
  filter_upwards [self_mem_nhdsWithin] with b hdb
  apply measure_open_le_of_vague_tendsto hv Metric.isOpen_ball
  filter_upwards [(hq.prodMk ht).eventually (h.eventually_ratio_lt hU hd hdb)] with i hi
  let : IsFiniteMeasureOnCompacts (parabolicAreaRescale (p i) (r i) μ) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  change parabolicAreaRescale (p i) (r i) μ (Metric.ball y R) ≤ _
  rw [← ofReal_measureReal measure_ball_lt_top.ne, real_ball_rescale_eq _ _ _ (hr i) hR]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi.le (by positivity))

/-- Every moving-center blow-up limit at an interior support point with locally
constant positive density `d > 0` is a single plane of multiplicity `d`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.flat_of_moving_limit
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    {p : ℕ → E} {r : ℕ → ℝ}
    (hs : ∀ i, p i ∈ (surfaceVarifoldMass W).support) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p i) (r i) W) atTop V) :
    ∃ P : SurfacePlane E, V = ENNReal.ofReal d • P.markedArea ∧
      TendstoLocallyHausdorff (fun i ↦ {z | p i + r i • z ∈ (surfaceVarifoldMass W).support})
        {z | P.val z = z} := by
  let := h.1
  let μ := surfaceVarifoldMass W
  let ν := surfaceVarifoldMass V
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i) μ) atTop ν := by
    simpa only [μ, ν, surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] using hv.surfaceVarifoldMass
  have h0 : (0 : E) ∈ ν.support := by
    have hl := h.lower_bound_at_moving_centers hU hp hr hz hm hden
      (tendsto_const_nhds (x := (0 : E))) (fun i ↦
        (mem_support_parabolicAreaRescale_iff _ _ _ (hr i)).mpr (by simpa using hs i))
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro R hR
    by_contra! hbad
    have hb := hl R hR
    rw [measureReal_def, nonpos_iff_eq_zero.mp hbad, ENNReal.toReal_zero, zero_div] at hb
    exact hd.not_ge hb
  have hball (y : E) (hy : y ∈ ν.support) (R : ℝ) (hR : 0 < R) :
      ν (Metric.ball y R) = ENNReal.ofReal ((Real.pi * R ^ 2) * d) := by
    refine le_antisymm (h.ball_le_of_moving_limit hU (hden.self_of_nhds hx) hp hr hz hm y hR) ?_
    have hl := h.lower_bound_on_spatial_limit hU hp hr hz hm hden y hy R hR
    have hh := (le_div_iff₀' (by positivity)).mp hl
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (ofReal_measureReal measure_ball_lt_top.ne)
  obtain ⟨P, hP, hS⟩ :=
    (h.stationary_of_moving_limit hU hp hr hz hv).eq_markedArea_of_uniform_disks h0 hd hball
  refine ⟨P, hP, ?_⟩
  have ht := h.tendstoLocallyHausdorff_spatial hU hd hden hp hr hz hm
  have ha (i : ℕ) : (parabolicAreaRescale (p i) (r i) (surfaceVarifoldMass W)).support =
      {z | p i + r i • z ∈ μ.support} := by
    ext z
    exact mem_support_parabolicAreaRescale_iff _ _ _ (hr i)
  simpa only [ha, ν, hS] using ht

/-- Subsequential joint vague and bilateral local Hausdorff convergence to a
single plane along arbitrary moving centers in the support. -/
public theorem IsWeakStaticSurfaceShrinkerOn.exists_moving_plane_subseq
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    {p : ℕ → E} {r : ℕ → ℝ}
    (hs : ∀ i, p i ∈ (surfaceVarifoldMass W).support) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (P : SurfacePlane E), StrictMono φ ∧
      VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p (φ i)) (r (φ i)) W)
        atTop (ENNReal.ofReal d • P.markedArea) ∧
      TendstoLocallyHausdorff (fun i ↦
        {z | p (φ i) + r (φ i) • z ∈ (surfaceVarifoldMass W).support}) {z | P.val z = z} := by
  let := h.1
  let μ := surfaceVarifoldMass W
  let m (i : ℕ) := parabolicAreaRescale (p i) (r i) μ
  let U' (i : ℕ) := parabolicSurfaceVarifoldRescale (p i) (r i) W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (i : ℕ) : IsFiniteMeasureOnCompacts (m i) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  have hK (K : Set (SurfaceVarifoldPoint E)) (hk : IsCompact K) :
      ∃ C : ℝ≥0, ∀ i, U' i K ≤ C := by
    obtain ⟨R, hR, hKR⟩ := (hk.image continuous_fst).isBounded.subset_ball_lt 0 (0 : E)
    let g (i : ℕ) := (m i).real (Metric.ball 0 R)
    have hp' := tendsto_nhdsWithin_iff.mpr ⟨hp, Eventually.of_forall hs⟩
    have ht : Tendsto (fun i ↦ r i * R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hz.mul_const R, Eventually.of_forall fun i ↦ mul_pos (hr i) hR⟩
    have hg : Tendsto g atTop (𝓝 ((Real.pi * R ^ 2) * d)) := by
      apply (((h.tendsto_ratio_of_constant_density hU hx hden).comp
        (hp'.prodMk ht)).const_mul (Real.pi * R ^ 2)).congr'
      filter_upwards with i
      dsimp [g, m]
      rw [real_ball_rescale_eq _ _ _ (hr i) hR, smul_zero, add_zero]
    obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto g hg).exists_norm_le
    refine ⟨D.toNNReal, fun i ↦ ?_⟩
    have hi : U' i K ≤ m i (Metric.ball 0 R) := by
      have he : surfaceVarifoldMass (U' i) = m i :=
        surfaceVarifoldMass_parabolicSurfaceVarifoldRescale _ _ _
      rw [← he, surfaceVarifoldMass, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
      exact measure_mono (fun q hq ↦ hKR (mem_image_of_mem Prod.fst hq))
    have hd' := hD (g i) (mem_range_self i)
    rw [Real.norm_eq_abs] at hd'
    exact hi.trans ((ofReal_measureReal measure_ball_lt_top.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_abs_self (g i)).trans hd')))
  obtain ⟨V, φ, hφ, hreg, hv⟩ := exists_vague_subseq_of_uniform_compact_mass U' hK
  obtain ⟨P, hP, ht⟩ := h.flat_of_moving_limit hU hx hd hden (p := p ∘ φ) (r := r ∘ φ)
    (fun _ ↦ hs _) (hp.comp hφ.tendsto_atTop) (fun _ ↦ hr _) (hz.comp hφ.tendsto_atTop) hv
  rw [hP] at hv
  exact ⟨φ, P, hφ, hv, ht⟩

/-- Uniform bilateral single-plane flatness jointly in the support center and
small scale around an interior point `x ∈ U` of locally constant positive density. -/
public theorem IsWeakStaticSurfaceShrinkerOn.uniformly_flat_of_constant_density
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    (K : Set E) (hK : IsCompact K) (T : Finset (SurfaceVarifoldPoint E → ℝ))
    (hT : ∀ f ∈ T, Continuous f ∧ HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[(surfaceVarifoldMass W).support] x ×ˢ 𝓝[>] (0 : ℝ), ∃ P : SurfacePlane E,
      let A := {v | z.1 + z.2 • v ∈ (surfaceVarifoldMass W).support}
      let B := {z | P.val z = z}
      K ∩ A ⊆ Metric.thickening ε B ∧ K ∩ B ⊆ Metric.thickening ε A ∧
        ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale z.1 z.2 W) -
          ∫ q, f q ∂(ENNReal.ofReal d • P.markedArea)| < ε := by
  by_contra hn
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually (eventually_mem_set.mpr
      (prod_mem_prod (self_mem_nhdsWithin (s := (surfaceVarifoldMass W).support))
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))))
  have hp : Tendsto (fun i ↦ (u i).1) atTop (𝓝 x) :=
    (tendsto_fst.comp hu).mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun i ↦ (u i).2) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_snd.comp hu).mono_right nhdsWithin_le_nhds
  obtain ⟨φ, P, hφ, hv, ht⟩ := h.exists_moving_plane_subseq hU hx hd hden
    (fun i ↦ (hu' i).2.1) hp (fun i ↦ (hu' i).2.2) hz
  have htests : ∀ᶠ j in atTop, ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale
      (u (φ j)).1 (u (φ j)).2 W) - ∫ q, f q ∂(ENNReal.ofReal d • P.markedArea)| < ε := by
    refine T.eventually_all.mpr fun f hf ↦ ?_
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (hv f (hT f hf).1 (hT f hf).2) ε hε
  obtain ⟨j, ⟨h1, h2⟩, h3⟩ := ((ht K hK ε hε).and htests).exists
  exact (hu' (φ j)).1 ⟨P, h1, h2, h3⟩

/-- A full linear two-plane lies in the positive tangent cone of the support at
each interior point `x ∈ U` of locally constant positive density. -/
public theorem IsWeakStaticSurfaceShrinkerOn.exists_plane_le_posTangentConeAt
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    ∃ L : Submodule ℝ E, Module.finrank ℝ L = 2 ∧
      (L : Set E) ⊆ posTangentConeAt (surfaceVarifoldMass W).support x := by
  obtain ⟨r, _, hr, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨φ, P, hφ, _, ht⟩ := h.exists_moving_plane_subseq hU hx hd hden (fun _ ↦ hx)
    tendsto_const_nhds hr hz
  obtain ⟨L, hL, he⟩ := P.property
  refine ⟨L, hL, fun v hv ↦ ht.subset_posTangentConeAt (r := r ∘ φ)
    (fun _ ↦ hr _) (hz.comp hφ.tendsto_atTop) ?_⟩
  exact show P.val v = v from he ▸ Submodule.starProjection_eq_self_iff.mpr hv

end LeanGeometry.Ilmanen1995
