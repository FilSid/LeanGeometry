module

public import LeanGeometry.Ilmanen1995.WeakDilationBrakke
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equality in radial mass growth for a stationary surface varifold -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact centered two-dimensional mass growth gives ordinary Lebesgue
measure times the growth coefficient in the squared-distance variable. -/
public theorem map_normSq_of_centered_ball_mass
    (W : Measure (SurfaceVarifoldPoint E)) (c : ℝ≥0)
    (hMass : ∀ r > 0, surfaceVarifoldMass W (Metric.ball 0 r) = (c : ℝ≥0∞) * ENNReal.ofReal (r^2)) :
    W.map (fun q ↦ ‖q.1‖^2) = (c : ℝ≥0∞) • volume.restrict (Ici 0) := by
  let Q (q : SurfaceVarifoldPoint E) := ‖q.1‖^2
  let μ := W.map Q
  let ν := (c : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ici 0)
  have hQ : Measurable Q := ((continuous_fst.norm).pow 2).measurable
  have hμ (b : ℝ) : μ (Iio b) = (c : ℝ≥0∞) * ENNReal.ofReal b := by
    rw [show μ = W.map Q from rfl, Measure.map_apply hQ measurableSet_Iio]
    by_cases hb : 0 < b
    · have hpre : Q ⁻¹' Iio b = (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.ball 0 (Real.sqrt b) := by
        ext q
        simp only [Q, mem_preimage, mem_Iio, Metric.mem_ball, dist_zero_right]
        rw [← sq_lt_sq₀ (norm_nonneg q.1) (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]
      rw [hpre, ← Measure.map_apply measurable_fst measurableSet_ball,
        ← surfaceVarifoldMass, hMass _ (Real.sqrt_pos.mpr hb), Real.sq_sqrt hb.le]
    · have hpre : Q ⁻¹' Iio b = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun q hq ↦
          (not_lt_of_ge ((le_of_not_gt hb).trans (sq_nonneg ‖q.1‖))) hq)
      simp [hpre, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hb)]
  have hν (b : ℝ) : ν (Iio b) = (c : ℝ≥0∞) * ENNReal.ofReal b := by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ici, Real.volume_Ico, sub_zero]
  have hfin (b : ℝ) : μ (Iio b) ≠ ⊤ := by rw [hμ]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  change μ = ν
  refine Measure.ext_of_Ico' _ _ (fun a b _ ↦ ne_top_of_le_ne_top (hfin b) (measure_mono Ico_subset_Iio_self)) ?_
  intro a b hab
  rw [← Iio_sdiff_Iio, measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
    (hfin a), measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
    (by rw [hν]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top),
    hμ, hμ, hν, hν]

private noncomputable def coneRadialTest (B : ℝ) (s : ℝ) : ℝ := expNegInvGlue (B-s)

private theorem contDiff_coneRadialTest (B : ℝ) : ContDiff ℝ 1 (coneRadialTest B) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem deriv_coneRadialTest_nonpos (B s : ℝ) : deriv (coneRadialTest B) s ≤ 0 :=
  (show Antitone (coneRadialTest B) from fun _ _ hab ↦
    expNegInvGlue.monotone (sub_le_sub_left hab _)).deriv_nonpos

private theorem deriv_coneRadialTest_neg {B s : ℝ} (hs : s < B) :
    deriv (coneRadialTest B) s < 0 := by
  have hEq : coneRadialTest B =ᶠ[𝓝 s] fun t ↦ Real.exp (-(B-t)⁻¹) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    have ht' : 0 < B - t := sub_pos.mpr ht
    simp [coneRadialTest, expNegInvGlue, not_le.mpr ht']
  rw [hEq.deriv_eq]
  have hIn : HasDerivAt (fun t : ℝ ↦ B-t) (-1) s := by
    change HasDerivAt ((fun _ ↦ B) - id) (-1) s
    simpa only [zero_sub] using (hasDerivAt_const s B).sub (hasDerivAt_id s)
  have hd := (hIn.inv (sub_ne_zero.mpr hs.ne')).neg.exp
  change HasDerivAt (fun t ↦ Real.exp (-(B-t)⁻¹)) _ s at hd
  rw [hd.deriv]
  change Real.exp (-(B-s)⁻¹) * -(- -1 / (B-s)^2) < 0
  have hp : 0 < Real.exp (-(B-s)⁻¹) / (B-s)^2 :=
    div_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hs))
  convert neg_lt_zero.mpr hp using 1
  ring

private theorem coneRadialTest_zero {B s : ℝ} (hs : B ≤ s) : coneRadialTest B s = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)

private theorem deriv_coneRadialTest_zero {B s : ℝ} (hs : B < s) :
    deriv (coneRadialTest B) s = 0 := by
  have hEq : coneRadialTest B =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    (show ∀ᶠ t in 𝓝 s, B < t from Ioi_mem_nhds hs).mono fun _ ht ↦ coneRadialTest_zero ht.le
  rw [hEq.deriv_eq, deriv_const]

private theorem integral_coneRadialTest_total_derivative {B : ℝ} (hB : 0 < B) :
    ∫ s in Ici (0 : ℝ), (coneRadialTest B s + s * deriv (coneRadialTest B) s) = 0 := by
  let A (s : ℝ) := coneRadialTest B s + s * deriv (coneRadialTest B) s
  have hc : Continuous A := (contDiff_coneRadialTest B).continuous.add
    (continuous_id.mul (contDiff_coneRadialTest B).continuous_deriv_one)
  have hD (s : ℝ) : HasDerivAt (fun t ↦ t * coneRadialTest B t) (A s) s := by
    change HasDerivAt (id * coneRadialTest B) (A s) s
    simpa only [A, id_eq, one_mul] using
      (hasDerivAt_id s).mul ((contDiff_coneRadialTest B).differentiable_one s).hasDerivAt
  have hI : (∫ s in 0..B, A s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hD s)
      (hc.intervalIntegrable _ _), coneRadialTest_zero le_rfl, mul_zero, zero_mul, sub_zero]
  rw [intervalIntegral.integral_of_le hB.le, ← integral_Icc_eq_integral_Ioc] at hI
  change (∫ s in Ici (0 : ℝ), A s) = 0
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (Icc_subset_Ici_self : Icc 0 B ⊆ Ici 0) ?_).trans hI
  intro s hs
  have hsB : B < s := lt_of_not_ge fun hh ↦ hs.2 ⟨hs.1, hh⟩
  simp only [A, coneRadialTest_zero hsB.le, deriv_coneRadialTest_zero hsB, mul_zero, add_zero]

private theorem hasCompactSupport_of_vanishing {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [Zero Y] {K : Set X} {f : X → Y}
    (hK : IsCompact K) (hZero : ∀ x ∉ K, f x = 0) : HasCompactSupport f := by
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (hZero x h)) hK.isClosed)

/-- Stationarity and exact two-dimensional centered mass growth force the
radial position to lie in the plane recorded by the varifold, almost everywhere. -/
public theorem ae_radialProjection_eq_of_stationary_ball_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hStationary : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      surfaceVarifoldFirstVariation W Y = 0)
    (c : ℝ≥0)
    (hMass : ∀ r > 0, surfaceVarifoldMass W (Metric.ball 0 r) = (c : ℝ≥0∞) * ENNReal.ofReal (r^2)) :
    ∀ᵐ q ∂W, q.2.val q.1 = q.1 := by
  have hl (R : ℝ) (hR : 0 < R) :
      ∀ᵐ q ∂W, ‖q.1‖ < R → q.2.val q.1 = q.1 := by
    let B := R^2
    let Q (x : E) := ‖x‖^2
    let φ := coneRadialTest B ∘ Q
    let Y (x : E) := φ x • x
    let A (s : ℝ) := coneRadialTest B s + s * deriv (coneRadialTest B) s
    let a (q : SurfaceVarifoldPoint E) := 2 * A (Q q.1)
    let D := surfaceVarifoldDivergence Y
    let K := (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.closedBall 0 R
    have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
    have hQ : ContDiff ℝ 1 Q := contDiff_norm_sq ℝ
    have hφ : ContDiff ℝ 1 φ := (contDiff_coneRadialTest B).comp hQ
    have hY : ContDiff ℝ 1 Y := hφ.smul contDiff_id
    have hOut (x : E) (hx : x ∉ Metric.closedBall 0 R) : B < Q x := by
      have hr : R < ‖x‖ := lt_of_not_ge fun h ↦ hx (by simpa [Metric.mem_closedBall] using h)
      exact (sq_lt_sq₀ hR.le (norm_nonneg x)).mpr hr
    have hYc : HasCompactSupport Y := hasCompactSupport_of_vanishing (isCompact_closedBall 0 R)
      (fun x hx ↦ by simp only [Y, φ, comp_apply, coneRadialTest_zero (hOut x hx).le, zero_smul])
    have hDc := continuous_surfaceVarifoldDivergence hY
    have hDi : Integrable D W := hDc.integrable_of_hasCompactSupport (hasCompactSupport_surfaceVarifoldDivergence hYc)
    have hAc : Continuous A := (contDiff_coneRadialTest B).continuous.add
      (continuous_id.mul (contDiff_coneRadialTest B).continuous_deriv_one)
    have hAi : Integrable a W :=
      (continuous_const.mul (hAc.comp (hQ.continuous.comp continuous_fst))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanishing hK fun q hq ↦ by
          have hb := hOut q.1 hq
          change 2 * A (Q q.1) = 0
          simp only [A, coneRadialTest_zero hb.le, deriv_coneRadialTest_zero hb, mul_zero, add_zero])
    have hIntA : ∫ q, a q ∂W = 0 := by
      simp only [a, integral_const_mul]
      let QW (q : SurfaceVarifoldPoint E) := Q q.1
      have hQW : Measurable QW := (hQ.continuous.comp continuous_fst).measurable
      rw [← integral_map (μ := W) (φ := QW) hQW.aemeasurable hAc.aestronglyMeasurable]
      change 2 * (∫ s, A s ∂W.map (fun q ↦ ‖q.1‖^2)) = 0
      rw [map_normSq_of_centered_ball_mass W c hMass,
        integral_smul_measure, integral_coneRadialTest_total_derivative (sq_pos_of_pos hR),
        smul_zero, mul_zero]
    have hIntD : ∫ q, D q ∂W = 0 := hStationary Y hY hYc
    have hEq (q : SurfaceVarifoldPoint E) :
        D q - a q = -2 * deriv (coneRadialTest B) (Q q.1) * ‖q.1 - q.2.val q.1‖^2 := by
      obtain ⟨L, _, hL⟩ := q.2.property
      have hInner : ⟪q.1,q.2.val q.1⟫_ℝ = ‖q.2.val q.1‖^2 := by
        rw [← hL]
        have h := L.starProjection_inner_eq_zero q.1 (L.starProjection q.1) (L.starProjection_apply_mem q.1)
        rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h
      have hPyth : Q q.1 = ‖q.2.val q.1‖^2 + ‖q.1 - q.2.val q.1‖^2 := by
        rw [← hL]
        simpa only [L.starProjection_orthogonal_val] using (Submodule.norm_sq_eq_add_norm_sq_starProjection q.1 L)
      have hQd : HasFDerivAt Q ((2 : ℝ) • innerSL ℝ q.1) q.1 := by
        convert (hasFDerivAt_id q.1).norm_sq using 1 <;> simp [Q, two_smul]
      have hφd := ((contDiff_coneRadialTest B).differentiable_one (Q q.1)).hasDerivAt.comp_hasFDerivAt q.1 hQd
      change HasFDerivAt φ _ q.1 at hφd
      dsimp only [D, Y]
      rw [surfaceVarifoldDivergence_smul_position hφ.differentiable_one, hφd.fderiv]
      simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, hInner, a, A, φ, comp_apply]
      rw [hPyth]
      ring
    have hz : (fun q ↦ D q - a q) =ᵐ[W] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae ?_ (hDi.sub hAi)).mp
      · rw [integral_sub' hDi hAi, hIntD, hIntA, sub_zero]
      · exact Eventually.of_forall fun q ↦ by
          change 0 ≤ D q - a q
          rw [hEq]
          exact mul_nonneg (by linarith [deriv_coneRadialTest_nonpos B (Q q.1)]) (sq_nonneg _)
    filter_upwards [hz] with q hq hqR
    have hb : Q q.1 < B := (sq_lt_sq₀ (norm_nonneg q.1) hR.le).mpr hqR
    have hNeg := deriv_coneRadialTest_neg hb
    have hPos : 0 < -2 * deriv (coneRadialTest B) (Q q.1) := by linarith
    change D q - a q = 0 at hq
    rw [hEq, mul_eq_zero, or_iff_not_imp_left, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at hq
    exact (hq hPos.ne').symm
  have hN : ∀ᵐ q ∂W, ∀ n : ℕ, ‖q.1‖ < ((n : ℝ)+1) → q.2.val q.1 = q.1 :=
    ae_all_iff.mpr fun n ↦ hl _ (by positivity)
  filter_upwards [hN] with q hq
  obtain ⟨n,hn⟩ := exists_nat_gt ‖q.1‖
  exact hq n (hn.trans (by linarith))

/-- The weighted spatial dilations of a stationary varifold with radial
tangency give the same integral on every signed compactly supported
(C^1) spatial test. -/
public theorem integral_dilateAreaMeasure_eq_of_stationary_radialProjection
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hStationary : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      surfaceVarifoldFirstVariation W Y = 0)
    (hRadial : ∀ᵐ q ∂W, q.2.val q.1 = q.1)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, φ x ∂dilateAreaMeasure a (surfaceVarifoldMass W)) =
      ∫ x, φ x ∂surfaceVarifoldMass W := by
  let μ := surfaceVarifoldMass W
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let F (t : ℝ) := ∫ x, φ x ∂dilateAreaMeasure (Real.sqrt (-t)) μ
  have hD (t : ℝ) (ht : t < 0) : HasDerivAt F 0 t := by
    let b := Real.sqrt (-t)
    let ψ (x : E) := φ (b • x)
    let Y (x : E) := ψ x • x
    let v (x : E) := -φ (b • x) - (b/2) * fderiv ℝ φ (b • x) x
    have hb : 0 < b := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.smul contDiff_id)
    have hY : ContDiff ℝ 1 Y := hψ.smul contDiff_id
    have hYc : HasCompactSupport Y := (hφc.comp_smul hb.ne').mono' fun x hx ↦ by
      contrapose hx
      have hz : ψ x = 0 := notMem_support.mp fun hh ↦ hx (subset_tsupport ψ hh)
      simp [Y, hz]
    have hvc : Continuous v := by
      have hbcont : Continuous (fun x : E ↦ b • x) := continuous_const.smul continuous_id
      exact (hφ.continuous.comp hbcont).neg.sub
        (continuous_const.mul (((hφ.continuous_fderiv one_ne_zero).comp hbcont).clm_apply continuous_id))
    have hv : (∫ x, v x ∂μ) = (-1 / 2) * surfaceVarifoldFirstVariation W Y := by
      rw [show μ = W.map Prod.fst from rfl,
        integral_map measurable_fst.aemeasurable hvc.aestronglyMeasurable,
        surfaceVarifoldFirstVariation, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hRadial] with q hq
      rw [show Y = fun x ↦ ψ x • x from rfl,
        surfaceVarifoldDivergence_smul_position hψ.differentiable_one, hq]
      have hScale : HasFDerivAt (fun x : E ↦ b • x) (b • ContinuousLinearMap.id ℝ E) q.1 :=
        (hasFDerivAt_id q.1).const_smul b
      have hψ' := ((hφ.differentiable_one (b • q.1)).hasFDerivAt).comp q.1 hScale
      change HasFDerivAt ψ _ q.1 at hψ'
      rw [hψ'.fderiv]
      simp only [v, ψ, ContinuousLinearMap.comp_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      ring
    have h := hasDerivAt_integral_dilateAreaMeasure_sqrt_neg (μ := μ) hφ hφc ht
    change HasDerivAt F (∫ x, v x ∂μ) t at h
    rwa [hv, hStationary Y hY hYc, mul_zero] at h
  have hEq : F (-(a^2)) = F (-1) := by
    apply isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
      (fun t ht ↦ (hD t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hD t ht).deriv)
    · exact neg_neg_of_pos (sq_pos_of_pos ha)
    · norm_num [mem_Iio]
  have hone : dilateAreaMeasure (1 : ℝ) μ = μ := by
    simp [dilateAreaMeasure]
  simpa only [F, neg_neg, Real.sqrt_one, Real.sqrt_sq ha.le, hone] using hEq

private theorem le_measure_open_of_smooth_test_le
    (μ ν : Measure E) [Measure.Regular μ] [Measure.Regular ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν)
    {U : Set E} (hU : IsOpen U) : μ U ≤ ν U := by
  rw [hU.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  let V := U ∩ Metric.ball 0 R
  have hV : IsOpen V := hU.inter Metric.isOpen_ball
  have hKV : K ⊆ V := subset_inter hKU hR
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (𝓘(ℝ, E)) (n := 1) hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr hKV)
  have hfc : HasCompactSupport f := hasCompactSupport_of_vanishing (isCompact_closedBall 0 R)
    (fun x hx ↦ hf0 (fun hxV ↦ hx (Metric.ball_subset_closedBall hxV.2)))
  calc
    μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) :=
      (f.2.continuous.integrable_of_hasCompactSupport hfc).measure_le_integral
        (.of_forall fun x ↦ (hf01 x).1) (fun x hx ↦ (hf1 hx).ge)
    _ ≤ ENNReal.ofReal (∫ x, f x ∂ν) := ENNReal.ofReal_le_ofReal (h f f.2.contDiff hfc)
    _ ≤ ν U := integral_le_measure (fun x _ ↦ (hf01 x).2)
      (fun x hx ↦ (hf0 (fun hxV ↦ hx hxV.1)).le)

/-- The spatial weight of a stationary, radially tangent varifold is
invariant under positive two-dimensional area dilations. -/
public theorem dilateAreaMeasure_eq_of_stationary_radialProjection
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hStationary : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      surfaceVarifoldFirstVariation W Y = 0)
    (hRadial : ∀ᵐ q ∂W, q.2.val q.1 = q.1)
    {a : ℝ} (ha : 0 < a) :
    dilateAreaMeasure a (surfaceVarifoldMass W) = surfaceVarifoldMass W := by
  let μ := surfaceVarifoldMass W
  let ν := dilateAreaMeasure a μ
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let : Measure.Regular μ := inferInstance
  let : Measure.Regular ν := (Measure.Regular.map (μ := μ) (Homeomorph.smulOfNeZero a ha.ne')).smul
    ENNReal.ofReal_ne_top
  apply Measure.OuterRegular.ext_isOpen
  intro U hU
  exact le_antisymm
    (le_measure_open_of_smooth_test_le ν μ (fun _ hf hfc ↦
      (integral_dilateAreaMeasure_eq_of_stationary_radialProjection W hStationary hRadial hf hfc ha).le) hU)
    (le_measure_open_of_smooth_test_le μ ν (fun _ hf hfc ↦
      (integral_dilateAreaMeasure_eq_of_stationary_radialProjection W hStationary hRadial hf hfc ha).ge) hU)

/-- Exact centered quadratic growth of a stationary surface varifold
implies positive-dilation homogeneity of its spatial weight. -/
public theorem dilateAreaMeasure_eq_of_stationary_ball_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hStationary : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      surfaceVarifoldFirstVariation W Y = 0)
    (c : ℝ≥0)
    (hMass : ∀ r > 0, surfaceVarifoldMass W (Metric.ball 0 r) = (c : ℝ≥0∞) * ENNReal.ofReal (r^2))
    {a : ℝ} (ha : 0 < a) :
    dilateAreaMeasure a (surfaceVarifoldMass W) = surfaceVarifoldMass W :=
  dilateAreaMeasure_eq_of_stationary_radialProjection W hStationary
    (ae_radialProjection_eq_of_stationary_ball_mass W hStationary c hMass) ha

end LeanGeometry.Ilmanen1995
