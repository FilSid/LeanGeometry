module

public import LeanGeometry.Ilmanen1995.ParabolicSurfaceVarifold
public import LeanGeometry.Ilmanen1995.WeakShrinkerAreaDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Centered spatial tangent varifolds of a weak static shrinker -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Stationarity means zero first variation against every compactly
supported C¹ ambient vector field. -/
@[expose] public def IsStationarySurfaceVarifold (V : Measure (SurfaceVarifoldPoint E)) : Prop :=
  ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → surfaceVarifoldFirstVariation V Y = 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def spatialZoomHomeomorph (y : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E :=
  (Homeomorph.subRight y).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr))

/-- Exact marginal of the centered joint varifold rescaling, evaluated on
an arbitrary open ball in the rescaled coordinates. -/
public theorem surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball
    (y x : E) {r : ℝ} (hr : 0 < r) (W : Measure (SurfaceVarifoldPoint E)) (R : ℝ) :
    surfaceVarifoldMass (parabolicSurfaceVarifoldRescale y r W) (Metric.ball x R) =
      ENNReal.ofReal (r⁻¹ ^ 2) * surfaceVarifoldMass W (Metric.ball (y + r • x) (r * R)) := by
  rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale, parabolicAreaRescale_ball y x hr]

/-- The joint dilation preserves local finiteness. The map is a proper
homeomorphism on the joint position–plane carrier. -/
public theorem isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale
    (y : E) {r : ℝ} (hr : 0 < r) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] : IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale y r W) := by
  let Q := (spatialZoomHomeomorph y hr.ne').prodCongr (Homeomorph.refl (SurfacePlane E))
  change IsFiniteMeasureOnCompacts (ENNReal.ofReal (r⁻¹ ^ 2) • W.map Q)
  let _ : IsFiniteMeasureOnCompacts (W.map Q) := Measure.IsFiniteMeasureOnCompacts.map W Q
  exact MeasureTheory.IsFiniteMeasureOnCompacts.smul (W.map Q) ENNReal.ofReal_ne_top

/-- A Radon varifold remains Radon under the actual spatial
position–plane dilation. -/
public theorem regular_parabolicSurfaceVarifoldRescale
    (y : E) {r : ℝ} (hr : 0 < r) (W : Measure (SurfaceVarifoldPoint E))
    [W.Regular] : (parabolicSurfaceVarifoldRescale y r W).Regular := by
  let Q := (spatialZoomHomeomorph y hr.ne').prodCongr (Homeomorph.refl (SurfacePlane E))
  change (ENNReal.ofReal (r⁻¹ ^ 2) • W.map Q).Regular
  let _ : (W.map Q).Regular := Measure.Regular.map Q
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

/-- The two-dimensional area factor and the spatial derivative combine
to give the inverse-length factor in the actual first variation. -/
public theorem surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale
    (y : E) (r : ℝ) (W : Measure (SurfaceVarifoldPoint E)) {Y : E → E}
    (hY : ContDiff ℝ 1 Y) :
    surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y r W) Y =
      r⁻¹ * surfaceVarifoldFirstVariation W (fun x ↦ Y (r⁻¹ • (x-y))) := by
  let A (x : E) := r⁻¹ • (x-y)
  let Q (q : SurfaceVarifoldPoint E) : SurfaceVarifoldPoint E := (A q.1,q.2)
  have hA : Continuous A := continuous_const.smul (continuous_id.sub continuous_const)
  have hQ : Measurable Q := ((hA.comp continuous_fst).prodMk continuous_snd).measurable
  have hDiv (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDivergence (Y ∘ A) q = r⁻¹ * surfaceVarifoldDivergence Y (Q q) := by
    have hAder : HasFDerivAt A (r⁻¹ • ContinuousLinearMap.id ℝ E) q.1 :=
      ((hasFDerivAt_id q.1).sub_const y).const_smul r⁻¹
    have hd : fderiv ℝ (Y ∘ A) q.1 = (fderiv ℝ Y (A q.1)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E) :=
      ((hY.differentiable_one (A q.1)).hasFDerivAt.comp q.1 hAder).fderiv
    have hS : (fderiv ℝ Y (A q.1)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E) =
        r⁻¹ • fderiv ℝ Y (A q.1) := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    unfold surfaceVarifoldDivergence
    rw [hd, hS, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]
  unfold surfaceVarifoldFirstVariation
  change (∫ q, surfaceVarifoldDivergence Y q ∂(ENNReal.ofReal (r⁻¹ ^ 2) • W.map Q)) =
    r⁻¹ * ∫ q, surfaceVarifoldDivergence (Y ∘ A) q ∂W
  rw [integral_smul_measure,
    integral_map hQ.aemeasurable (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  simp_rw [hDiv, integral_const_mul]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- First-variation drift in the centered spatial zoom. It retains the
plane at the original point while its magnitude is rescaled by length. -/
@[expose] public noncomputable def weakStaticSpatialRescaleDrift (y : E) (r : ℝ)
    (q : SurfaceVarifoldPoint E) : E :=
  (r/2) • surfaceVarifoldNormalPosition (y + r • q.1,q.2)

/-- The exact rescaled first variation of a weak static shrinker is its
lifted normal drift in the rescaled coordinates. -/
public theorem IsWeakStaticSurfaceShrinker.firstVariation_spatialRescale_eq_drift
    {W : Measure (SurfaceVarifoldPoint E)} (hW : IsWeakStaticSurfaceShrinker W)
    (y : E) {r : ℝ} (hr : 0 < r) {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y r W) Y =
      ∫ q, ⟪weakStaticSpatialRescaleDrift y r q,Y q.1⟫_ℝ ∂parabolicSurfaceVarifoldRescale y r W := by
  let A (x : E) := r⁻¹ • (x-y)
  let Q (q : SurfaceVarifoldPoint E) : SurfaceVarifoldPoint E := (A q.1,q.2)
  let Y₀ := Y ∘ A
  have hA : Continuous A := continuous_const.smul (continuous_id.sub continuous_const)
  have hQ : Measurable Q := ((hA.comp continuous_fst).prodMk continuous_snd).measurable
  have hY₀ : ContDiff ℝ 1 Y₀ := hY.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hY₀c : HasCompactSupport Y₀ := hYc.comp_homeomorph (spatialZoomHomeomorph y hr.ne')
  have hBack : Continuous (fun q : SurfaceVarifoldPoint E ↦ (y + r • q.1,q.2)) :=
    (continuous_const.add (continuous_const.smul continuous_fst)).prodMk continuous_snd
  have hN : Continuous (weakStaticSpatialRescaleDrift y r) :=
    (continuous_surfaceVarifoldNormalPosition.comp hBack).const_smul _
  have hDot : Continuous (fun q : SurfaceVarifoldPoint E ↦
      ⟪weakStaticSpatialRescaleDrift y r q,Y q.1⟫_ℝ) :=
    hN.inner (hY.continuous.comp continuous_fst)
  rw [surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale y r W hY]
  change r⁻¹ * surfaceVarifoldFirstVariation W Y₀ = _
  rw [hW Y₀ hY₀ hY₀c]
  change r⁻¹ * ((1/2 : ℝ) * ∫ q, surfaceVarifoldDriftTest Y₀ q ∂W) =
    ∫ q, ⟪weakStaticSpatialRescaleDrift y r q,Y q.1⟫_ℝ ∂(ENNReal.ofReal (r⁻¹ ^ 2) • W.map Q)
  rw [integral_smul_measure, integral_map hQ.aemeasurable hDot.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hPos : y + r • A q.1 = q.1 := by
    change y + r • (r⁻¹ • (q.1-y)) = q.1
    rw [smul_smul, mul_inv_cancel₀ hr.ne',one_smul,add_comm,sub_add_cancel]
  change r⁻¹ * ((1/2 : ℝ) * ⟪surfaceVarifoldNormalPosition q,Y (A q.1)⟫_ℝ) =
    r⁻¹ ^ 2 * ⟪(r/2) • surfaceVarifoldNormalPosition (y + r • A q.1,q.2),Y (A q.1)⟫_ℝ
  rw [hPos,real_inner_smul_left]
  field_simp [hr.ne']


/-- The actual first variation of the rescaled shrinker is at most a
linear factor in the spatial scale times the rescaled local mass. -/
public theorem IsWeakStaticSurfaceShrinker.abs_firstVariation_spatialRescale_le
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) {r : ℝ} (hr : 0 < r)
    {Y : E → E} (hY : ContDiff ℝ 1 Y)
    {R B : ℝ} (hYS : tsupport Y ⊆ Metric.ball 0 R)
    (hB : ∀ x ∈ Metric.ball (0 : E) R, ‖Y x‖ ≤ B) :
    |surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y r W) Y| ≤
      ((r/2) * (‖y‖ + r*R) * B) *
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale y r W)).real (Metric.ball 0 R) := by
  let V := parabolicSurfaceVarifoldRescale y r W
  let U := (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.ball 0 R
  let f (q : SurfaceVarifoldPoint E) := ⟪weakStaticSpatialRescaleDrift y r q,Y q.1⟫_ℝ
  let C := (r/2) * (‖y‖ + r*R) * B
  let _ : IsFiniteMeasureOnCompacts V := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale y hr W
  have hU : MeasurableSet U := measurable_fst measurableSet_ball
  have hK : IsCompact ((Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.closedBall 0 R) :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall (0 : E) R)
  have hFin : V U ≠ ⊤ :=
    ((measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt hK.measure_lt_top).ne
  have hYc : HasCompactSupport Y := (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport Y)
    (hYS.trans Metric.ball_subset_closedBall)
  have hOut (q : SurfaceVarifoldPoint E) (hq : q ∉ U) : f q = 0 := by
    have h0 : Y q.1 = 0 := notMem_support.mp fun hn ↦ hq (hYS (subset_tsupport _ hn))
    simp only [f,h0,inner_zero_right]
  have hBd (q : SurfaceVarifoldPoint E) (hq : q ∈ U) : ‖f q‖ ≤ C := by
    have hx : ‖q.1‖ < R := by simpa only [U,mem_preimage,Metric.mem_ball,dist_zero_right] using hq
    have hNorm : ‖y + r • q.1‖ ≤ ‖y‖ + r*R := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hx.le hr.le
    have hD : ‖weakStaticSpatialRescaleDrift y r q‖ ≤ (r/2) * (‖y‖ + r*R) := by
      rw [weakStaticSpatialRescaleDrift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (half_pos hr).le]
      exact mul_le_mul_of_nonneg_left ((norm_surfaceVarifoldNormalPosition_le (y+r • q.1,q.2)).trans hNorm)
        (half_pos hr).le
    change ‖⟪weakStaticSpatialRescaleDrift y r q,Y q.1⟫_ℝ‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hD (hB q.1 hq) (norm_nonneg _) (hD.trans' (norm_nonneg _)))
  rw [hW.firstVariation_spatialRescale_eq_drift y hr hY hYc]
  change |∫ q, f q ∂V| ≤ C * (surfaceVarifoldMass V).real (Metric.ball 0 R)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOut, ← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le (f := f) (integrableOn_const hFin : Integrable (fun _ ↦ C) (V.restrict U))
    ((ae_restrict_mem hU).mono hBd)
  rw [integral_const, smul_eq_mul, mul_comm ((V.restrict U).real univ)] at hh
  have hMass : (V.restrict U).real univ = (surfaceVarifoldMass V).real (Metric.ball 0 R) := by
    rw [Measure.real, Measure.restrict_apply_univ, surfaceVarifoldMass, Measure.real,
      Measure.map_apply measurable_fst measurableSet_ball]
  simpa only [hMass] using hh

set_option maxHeartbeats 600000 in
private theorem eventually_bounded_spatialRescale_ball_mass
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) {ι : Type*} {l : Filter ι}
    (r : ι → ℝ) (hr : ∀ j, 0 < r j) (hZero : Tendsto r l (𝓝 0)) {R : ℝ} (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in l,
      (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale y (r j) W)).real (Metric.ball 0 R) ≤ A := by
  obtain ⟨θ,hθ,hlim⟩ := exists_finite_weakStaticShrinker_areaDensity W hW y
  have hTime : Tendsto (fun j ↦ r j * R) l (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hZero.mul_const R, Eventually.of_forall fun j ↦ mul_pos (hr j) hR⟩
  have hC : 0 ≤ Real.pi * R ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  refine ⟨(Real.pi * R ^ 2) * (θ+1), mul_nonneg hC (by linarith), ?_⟩
  filter_upwards [(hlim.comp hTime).eventually (eventually_lt_nhds (lt_add_one θ))] with j hj
  rw [Measure.real, surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball y 0 (hr j), smul_zero, add_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hEq : (r j)⁻¹ ^ 2 * (surfaceVarifoldMass W (Metric.ball y (r j*R))).toReal =
      (Real.pi * R ^ 2) * ((surfaceVarifoldMass W).real (Metric.ball y (r j*R)) /
        (Real.pi * (r j*R)^2)) := by
    unfold Measure.real
    field_simp [(hr j).ne', hR.ne', Real.pi_ne_zero]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hj.le hC

set_option maxHeartbeats 700000 in
/-- Along any positive sequence of spatial scales tending to zero, the
actual first variation of the rescaled weak static shrinker tends to zero.
The local rescaled mass bounds follow from its finite area density. -/
public theorem IsWeakStaticSurfaceShrinker.tendsto_firstVariation_spatialRescale
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) {ι : Type*} {l : Filter ι}
    (r : ι → ℝ) (hr : ∀ j, 0 < r j) (hZero : Tendsto r l (𝓝 0))
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    Tendsto (fun j ↦ surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y (r j) W) Y)
      l (𝓝 0) := by
  obtain ⟨R,hR,hYS⟩ := hYc.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨B,hB⟩ := hYc.exists_bound_of_continuousOn hY.continuous.continuousOn
  let K := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hKbd (x : E) (_ : x ∈ Metric.ball (0 : E) R) : ‖Y x‖ ≤ K := by
    by_cases hx : x ∈ tsupport Y
    · exact (hB x hx).trans (le_max_left _ _)
    · have h0 : Y x = 0 := notMem_support.mp fun hn ↦ hx (subset_tsupport _ hn)
      simpa only [h0,norm_zero] using hK
  obtain ⟨A,_,hA⟩ := eventually_bounded_spatialRescale_ball_mass hW y r hr hZero hR
  let f (j : ι) := surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale y (r j) W) Y
  have hUp : Tendsto (fun j ↦ ((r j/2) * (‖y‖ + r j * R) * K) * A) l (𝓝 0) := by
    simpa only [zero_div, zero_mul, add_zero] using
      (((hZero.div_const (2 : ℝ)).mul (tendsto_const_nhds.add (hZero.mul_const R))).mul_const K).mul_const A
  have hAbs : Tendsto (fun j ↦ |f j|) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
    filter_upwards [hA] with j hj
    exact (hW.abs_firstVariation_spatialRescale_le y (hr j) hY hYS hKbd).trans
      (mul_le_mul_of_nonneg_left hj (mul_nonneg
        (mul_nonneg (half_pos (hr j)).le (add_nonneg (norm_nonneg _) (mul_nonneg (hr j).le hR.le))) hK))
  simpa [f, Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hAbs) :
    Tendsto f l (𝓝 0))

/-- Any joint vague spatial tangent of the actual weak static shrinker
is stationary. The scales may be any positive family tending to zero
along a nontrivial filter. -/
public theorem IsWeakStaticSurfaceShrinker.stationary_of_vague_spatialRescale
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) {ι : Type*} {l : Filter ι} [l.NeBot]
    (r : ι → ℝ) (hr : ∀ j, 0 < r j) (hZero : Tendsto r l (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)}
    (hV : VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale y (r j) W) l V) :
    IsStationarySurfaceVarifold V := by
  intro Y hY hYc
  exact tendsto_nhds_unique (hV.firstVariation hY hYc)
    (hW.tendsto_firstVariation_spatialRescale y r hr hZero hY hYc)

end LeanGeometry.Ilmanen1995
