module

public import LeanGeometry.Ilmanen1995.LocalWeakShrinkerMonotonicity
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normal radial excess of a local weak shrinker

Keep the normal term in the radial test of `LocalWeakShrinkerMonotonicity`.
The second cutoff mass is taken against the squared normal displacement times
W. Its derivative costs at most r⁴ times the corresponding ratio derivative.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def radialSq (y : E) (q : SurfaceVarifoldPoint E) : ℝ :=
  ‖(q.1 - y) - q.2.val (q.1 - y)‖ ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem radialSq_cont (y : E) : Continuous (radialSq y) :=
  (continuous_surfaceVarifoldNormalPosition.comp
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.pow 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem radialSq_eq (y : E) (q : SurfaceVarifoldPoint E) :
    radialSq y q = ‖q.1 - y‖ ^ 2 - ⟪q.1 - y, q.2.val (q.1 - y)⟫_ℝ := by
  let w := q.1 - y
  have hi : ⟪w, q.2.val w⟫_ℝ = ‖q.2.val w‖ ^ 2 := by
    obtain ⟨L, _, hL⟩ := q.2.property
    rw [← hL, real_inner_comm]
    exact L.re_inner_starProjection_eq_normSq w
  change ‖w - q.2.val w‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, q.2.val w⟫_ℝ
  rw [norm_sub_sq_real, hi]
  ring

private noncomputable def radialWeight (W : Measure (SurfaceVarifoldPoint E)) (y : E) :=
  W.withDensity (fun q ↦ ENNReal.ofReal (radialSq y q))

private theorem radialWeight_finite (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] (y : E) : IsFiniteMeasureOnCompacts (radialWeight W y) := by
  constructor
  intro K hK
  rw [radialWeight, withDensity_apply _ hK.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal ((radialSq_cont y).continuousOn.integrableOn_compact hK)
      (Eventually.of_forall fun q ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

private theorem radialWeight_ball (W : Measure (SurfaceVarifoldPoint E)) (y : E) (r : ℝ) :
    (surfaceVarifoldMass (radialWeight W y)).real (ball y r) =
      ∫ q in Prod.fst ⁻¹' ball y r, radialSq y q ∂W := by
  rw [measureReal_def, surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball,
    ← measureReal_def, radialWeight, withDensity_real_apply_eq_integral
      (radialSq_cont y).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top)
      (measurable_fst measurableSet_ball).nullMeasurableSet]
  simp only [radialSq, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem radialWeight_ball_le (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] (y : E) (r : ℝ) :
    (surfaceVarifoldMass (radialWeight W y)).real (ball y r) ≤
      r ^ 2 * (surfaceVarifoldMass W).real (ball y r) := by
  let S : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' ball y r
  have hK : IsCompact (Prod.fst ⁻¹' closedBall y r : Set (SurfaceVarifoldPoint E)) :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hs : S ⊆ Prod.fst ⁻¹' closedBall y r := preimage_mono ball_subset_closedBall
  rw [radialWeight_ball]
  calc
    _ ≤ ∫ _ in S, r ^ 2 ∂W := by
      refine setIntegral_mono_on
        (((radialSq_cont y).continuousOn.integrableOn_compact hK).mono_set hs)
        (integrableOn_const (measure_mono hs |>.trans_lt hK.measure_lt_top).ne)
        (measurable_fst measurableSet_ball) ?_
      intro q hq
      have h : ‖q.1 - y‖ ≤ r := by simpa only [mem_preimage, mem_closedBall, dist_eq_norm] using hs hq
      exact pow_le_pow_left₀ (norm_nonneg (surfaceVarifoldNormalPosition (q.1 - y, q.2)))
        ((norm_surfaceVarifoldNormalPosition_le (q.1 - y, q.2)).trans h) 2
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, measureReal_def,
        surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball]

private theorem radialWeight_deriv (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] (y : E) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hSupp : ∀ s ≥ 1, φ s = 0) {r : ℝ} (hr : 0 < r) :
    deriv (weakShrinkerRadialCutoffMass (radialWeight W y) y φ) r =
      ∫ q, radialSq y q * (-(2 / r) * (‖q.1 - y‖ ^ 2 / r ^ 2) * deriv φ (‖q.1 - y‖ ^ 2 / r ^ 2)) ∂W := by
  let := radialWeight_finite W y
  rw [(hasDerivAt_weakShrinkerRadialCutoffMass (radialWeight W y) y hφ hSupp hr).deriv,
    radialWeight, integral_withDensity_eq_integral_toReal_smul
      (radialSq_cont y).measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [radialSq, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

private theorem radialExcess_differential
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) (y : E)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ s, 0 ≤ φ s)
    (hMono : Antitone φ) (hSupp : ∀ s ≥ 1, φ s = 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hSub : closedBall y r ⊆ U) :
    0 ≤ deriv (weakShrinkerRadialCutoffMass (radialWeight W y) y φ) r ∧
    2 * weakShrinkerRadialCutoffMass W y φ r -
      r * deriv (weakShrinkerRadialCutoffMass W y φ) r +
      (1 / r) * deriv (weakShrinkerRadialCutoffMass (radialWeight W y) y φ) r ≤
      ((‖y‖ + R) / 2) * r * weakShrinkerRadialCutoffMass W y φ r := by
  let := hW.1
  let Q (x : E) := ‖x - y‖ ^ 2 / r ^ 2
  let ζ := φ ∘ Q
  let Y (x : E) := ζ x • (x - y)
  let A (q : SurfaceVarifoldPoint E) := ζ q.1
  let d (q : SurfaceVarifoldPoint E) := -(2 / r) * Q q.1 * deriv φ (Q q.1)
  let N (q : SurfaceVarifoldPoint E) := radialSq y q * d q
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' closedBall y r
  have hζ : ContDiff ℝ 1 ζ := by
    have hQ : ContDiff ℝ 1 Q :=
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)
    exact hφ.comp hQ
  have hY : ContDiff ℝ 1 Y := hζ.smul (contDiff_id.sub contDiff_const)
  have hQoutside (x : E) (hx : x ∉ closedBall y r) : 1 < Q x := by
    have h := lt_of_not_ge (fun h ↦ hx (by simpa only [mem_closedBall, dist_eq_norm] using h))
    unfold Q
    exact (lt_div_iff₀ (sq_pos_of_pos hr)).mpr
      (by simpa only [one_mul] using (sq_lt_sq₀ hr.le (norm_nonneg _)).2 h)
  have hζoutside (x : E) (hx : x ∉ closedBall y r) : ζ x = 0 :=
    hSupp _ (hQoutside x hx).le
  have hYzero (x : E) (hx : x ∉ closedBall y r) : Y x = 0 := by
    simp only [Y, hζoutside x hx, zero_smul]
  have hYc : HasCompactSupport Y :=
    compactSupport_of_zero_outside (isCompact_closedBall y r) hYzero
  have hYsupp : tsupport Y ⊆ U :=
    (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hYzero x h))
      isClosed_closedBall).trans hSub
  have hK : IsCompact K :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hAi : Integrable A W := (hζ.continuous.comp continuous_fst).integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK (fun q hq ↦ hζoutside q.1 hq))
  have hQc : Continuous Q := (continuous_id.sub continuous_const).norm.pow 2 |>.div_const _
  have hdC : Continuous d :=
    (continuous_const.mul (hQc.comp continuous_fst)).mul
      (hφ.continuous_deriv_one.comp (hQc.comp continuous_fst))
  have hdZero (q : SurfaceVarifoldPoint E) (hq : q ∉ K) : d q = 0 := by
    have hEv : φ =ᶠ[𝓝 (Q q.1)] fun _ ↦ (0 : ℝ) :=
      (show ∀ᶠ z in 𝓝 (Q q.1), 1 < z from Ioi_mem_nhds (hQoutside q.1 hq)).mono
        (fun s hs ↦ hSupp s hs.le)
    simp only [d, hEv.deriv_eq, deriv_const, mul_zero]
  have hdI : Integrable d W := hdC.integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK hdZero)
  have hNI : Integrable N W := ((radialSq_cont y).mul hdC).integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK (fun q hq ↦ by change radialSq y q * d q = 0; rw [hdZero q hq, mul_zero]))
  have hNpos (q : SurfaceVarifoldPoint E) : 0 ≤ N q := by
    refine mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos ?_ hMono.deriv_nonpos)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by unfold Q; positivity)
  have hDi := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hYc) (μ := W)
  have hWi := (continuous_surfaceVarifoldDriftTest hY.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDriftTest hYc) (μ := W)
  have hD (q : SurfaceVarifoldPoint E) :
      2 * A q - r * d q + (1 / r) * N q ≤ surfaceVarifoldDivergence Y q := by
    let w := q.1 - y
    have hQ : HasFDerivAt Q ((2 / r ^ 2) • innerSL ℝ w) q.1 := by
      have hd := (((hasFDerivAt_id q.1).sub_const y).norm_sq).const_smul ((r ^ 2)⁻¹)
      convert hd using 1
      · funext x
        simp only [Q, id_eq, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      · ext x
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          _root_.smul_apply, smul_eq_mul, w, id_eq, div_eq_mul_inv]
        ring
    have hζD : fderiv ℝ ζ q.1 =
        deriv φ (Q q.1) • ((2 / r ^ 2) • innerSL ℝ w) :=
      ((hφ.differentiable_one _).hasDerivAt.comp_hasFDerivAt q.1 hQ).fderiv
    have hProd : deriv φ (Q q.1) * (2 / r ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hMono.deriv_nonpos (by positivity)
    have hEq : 2 * A q - r * d q =
        2 * ζ q.1 + (deriv φ (Q q.1) * (2 / r ^ 2)) * ‖w‖ ^ 2 := by
      dsimp only [A, d, Q, w]
      field_simp [hr.ne']
      ring
    rw [hEq, show surfaceVarifoldDivergence Y q =
      surfaceVarifoldDivergence (fun x ↦ ζ x • (x - y)) q from rfl,
      surfaceVarifoldDivergence_smul_displacement hζ.differentiable_one y q, hζD]
    change _ ≤ 2 * ζ q.1 + (deriv φ (Q q.1) • ((2 / r ^ 2) • innerSL ℝ w)) (q.2.val w)
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
    by_cases ho : q ∈ K
    · have hnorm : ‖q.1 - y‖ ≤ r := by
        simpa only [K, mem_preimage, mem_closedBall, dist_eq_norm] using ho
      have hq : Q q.1 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by
        rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm _)
      have hn : 0 ≤ radialSq y q := sq_nonneg _
      have ht := mul_le_mul_of_nonneg_left hq (mul_nonneg (neg_nonneg.mpr hProd) hn)
      have hNeq : 1 / r * N q =
          -(deriv φ (Q q.1) * (2 / r ^ 2)) * radialSq y q * Q q.1 := by
        unfold N d
        field_simp
      rw [hNeq]
      rw [radialSq_eq] at ht ⊢
      dsimp only [w]
      linarith only [ht]
    · have hEv : φ =ᶠ[𝓝 (Q q.1)] fun _ ↦ (0 : ℝ) :=
        (show ∀ᶠ z in 𝓝 (Q q.1), 1 < z from Ioi_mem_nhds (hQoutside q.1 ho)).mono
          (fun s hs ↦ hSupp s hs.le)
      simp only [N, hdZero q ho, hEv.deriv_eq, deriv_const, zero_mul, mul_zero, add_zero, le_refl]
  have hWpoint (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDriftTest Y q ≤ (‖y‖ + R) * r * A q := by
    by_cases hq : q ∈ K
    · have hr' : ‖q.1 - y‖ ≤ r := by
        simpa only [K, mem_preimage, mem_closedBall, dist_eq_norm] using hq
      have hy : ‖q.1‖ ≤ ‖y‖ + R := by
        calc
          _ = ‖(q.1 - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖q.1 - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖y‖ + R := by linarith
      have hN := (norm_surfaceVarifoldNormalPosition_le q).trans hy
      have hA₀ : 0 ≤ A q := hφ₀ _
      change ⟪surfaceVarifoldNormalPosition q, ζ q.1 • (q.1 - y)⟫_ℝ ≤ _
      rw [real_inner_smul_right, show ζ q.1 = A q from rfl, mul_comm ((‖y‖ + R) * r)]
      apply mul_le_mul_of_nonneg_left _ hA₀
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul hN hr' (norm_nonneg _) ((norm_nonneg y).trans (by linarith)))
    · simp only [surfaceVarifoldDriftTest, Y, A, hζoutside q.1 hq, zero_smul,
        inner_zero_right, mul_zero, le_refl]
  have hDint : (∫ q, 2 * A q - r * d q + (1 / r) * N q ∂W) ≤ surfaceVarifoldFirstVariation W Y :=
    integral_mono (((hAi.const_mul 2).sub (hdI.const_mul r)).add (hNI.const_mul _)) hDi hD
  have hWint := integral_mono hWi (hAi.const_mul ((‖y‖ + R) * r)) hWpoint
  have hIdent := hW.2 Y hY hYc hYsupp
  change surfaceVarifoldFirstVariation W Y = _ at hIdent
  have hJ : Integrable (fun q ↦ 2 * A q - r * d q) W := (hAi.const_mul 2).sub (hdI.const_mul r)
  rw [integral_add hJ (hNI.const_mul (1 / r)),
    integral_sub (hAi.const_mul 2) (hdI.const_mul r), integral_const_mul, integral_const_mul,
    integral_const_mul] at hDint
  rw [integral_const_mul] at hWint
  rw [radialWeight_deriv W y hφ hSupp hr,
    (hasDerivAt_weakShrinkerRadialCutoffMass W y hφ hSupp hr).deriv]
  refine ⟨integral_nonneg hNpos, ?_⟩
  change 2 * (∫ q, A q ∂W) - r * (∫ q, d q ∂W) + (1 / r) * (∫ q, N q ∂W) ≤
    ((‖y‖ + R) / 2) * r * (∫ q, A q ∂W)
  change (∫ q, surfaceVarifoldDriftTest Y q ∂W) ≤ ((‖y‖ + R) * r) * ∫ q, A q ∂W at hWint
  linarith only [hDint, hWint, hIdent]

private theorem radialExcess_cutoff_mono
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {y : E} {L : ℝ}
    (hSub : ball y L ⊆ U)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ s, 0 ≤ φ s)
    (hMono : Antitone φ) (hSupp : ∀ s ≥ 1, φ s = 0) :
    MonotoneOn (fun r ↦ Real.exp (((‖y‖ + L) / 2) * r) / r ^ 2 *
      weakShrinkerRadialCutoffMass W y φ r -
      weakShrinkerRadialCutoffMass (radialWeight W y) y φ r / L ^ 4) (Ioc 0 L) := by
  let := hW.1
  let := radialWeight_finite W y
  let k := (‖y‖ + L) / 2
  let M := weakShrinkerRadialCutoffMass W y φ
  let N := weakShrinkerRadialCutoffMass (radialWeight W y) y φ
  let F (r : ℝ) := Real.exp (k * r) / r ^ 2 * M r - N r / L ^ 4
  have hD (r : ℝ) (hr : 0 < r) :
      HasDerivAt F (Real.exp (k * r) / r ^ 3 * (r * deriv M r + (k * r - 2) * M r) -
        deriv N r / L ^ 4) r := by
    have hE : HasDerivAt (fun s ↦ Real.exp (k * s)) (Real.exp (k * r) * k) r := by
      have hh := (Real.hasDerivAt_exp (k * r)).comp r ((hasDerivAt_id r).const_mul k)
      simpa [Function.comp_def] using hh
    have hm : HasDerivAt M (deriv M r) r :=
      (hasDerivAt_weakShrinkerRadialCutoffMass W y hφ hSupp hr).differentiableAt.hasDerivAt
    have hn : HasDerivAt N (deriv N r) r :=
      (hasDerivAt_weakShrinkerRadialCutoffMass (radialWeight W y) y hφ hSupp hr).differentiableAt.hasDerivAt
    refine HasDerivAt.sub ?_ (hn.div_const _)
    refine ((hE.div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')).mul hm).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp [hr.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun r hr ↦ (hD r hr.1).continuousAt.continuousWithinAt
  · intro r hr
    exact (hD r (interior_subset hr).1).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioc] at hr
    obtain ⟨hr, hrL⟩ := hr
    have hL := hr.trans hrL
    rw [(hD r hr).deriv, sub_nonneg]
    obtain ⟨hn, h⟩ := radialExcess_differential hW y hφ hφ₀ hMono hSupp hr hrL.le
      ((closedBall_subset_ball hrL).trans hSub)
    change 0 ≤ deriv N r at hn
    change 2 * M r - r * deriv M r + 1 / r * deriv N r ≤ k * r * M r at h
    calc
      deriv N r / L ^ 4 ≤ deriv N r / r ^ 4 :=
        div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ hr.le hrL.le 4)
      _ = 1 / r ^ 3 * (1 / r * deriv N r) := by ring
      _ ≤ Real.exp (k * r) / r ^ 3 * (1 / r * deriv N r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right (Real.one_le_exp (by unfold k; positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)

private theorem radialExcess_cutoff_limit (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] (y : E) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ weakShrinkerRadialCutoffMass W y (radialCutoffApprox n) r) atTop
      (𝓝 ((surfaceVarifoldMass W).real (ball y r))) := by
  let S : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' ball y r
  let Q (q : SurfaceVarifoldPoint E) := ‖q.1-y‖ ^ 2 / r^2
  let F (n : ℕ) (q : SurfaceVarifoldPoint E) := radialCutoffApprox n (Q q)
  let B := S.indicator (fun _ ↦ (1 : ℝ))
  have hS : MeasurableSet S := measurable_fst measurableSet_ball
  have hK : IsCompact (Prod.fst ⁻¹' closedBall y r : Set (SurfaceVarifoldPoint E)) :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hBi : Integrable B W := (integrable_indicator_iff hS).mpr
    (integrableOn_const ((measure_mono (preimage_mono ball_subset_closedBall)).trans_lt
      hK.measure_lt_top).ne)
  have hQ (q : SurfaceVarifoldPoint E) : q ∈ S ↔ Q q < 1 := by
    change dist q.1 y < r ↔ ‖q.1-y‖ ^ 2 / r^2 < 1
    rw [div_lt_iff₀ (sq_pos_of_pos hr), one_mul, dist_eq_norm,
      sq_lt_sq₀ (norm_nonneg _) hr.le]
  have hFc (n : ℕ) : Continuous (F n) :=
    (contDiff_radialCutoffApprox n).continuous.comp
      (((continuous_fst.sub continuous_const).norm.pow 2).div_const _)
  have hEq : (surfaceVarifoldMass W).real (ball y r) = ∫ q, B q ∂W := by
    rw [measureReal_def, surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball,
      show B = _ from rfl, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [hEq]
  refine tendsto_integral_of_dominated_convergence (F := F) B
    (fun n ↦ (hFc n).aestronglyMeasurable) hBi ?_ ?_
  · intro n
    refine Eventually.of_forall fun q ↦ ?_
    rw [Real.norm_of_nonneg (show 0 ≤ F n q from radialCutoffApprox_nonneg _ _)]
    by_cases hq : q ∈ S
    · rw [show B q = 1 from indicator_of_mem hq _]
      exact Real.smoothTransition.le_one _
    · simp only [B, indicator_of_notMem hq, F,
        radialCutoffApprox_eq_zero _ _ (le_of_not_gt (mt (hQ q).mpr hq)), le_refl]
  · refine Eventually.of_forall fun q ↦ tendsto_const_nhds.congr' ?_
    by_cases hq : q ∈ S
    · have hq' : 0 < 1-Q q := sub_pos.mpr ((hQ q).mp hq)
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1-Q q))
      filter_upwards [eventually_ge_atTop n] with m hm
      have h : 1 ≤ (m : ℝ) * (1-Q q) := (div_le_iff₀ hq').mp (hn.trans (Nat.cast_le.mpr hm))
      simp only [B, indicator_of_mem hq, F, radialCutoffApprox, Real.smoothTransition.one_of_one_le h]
    · exact Eventually.of_forall fun n ↦ by
        simp only [B, indicator_of_notMem hq, F,
          radialCutoffApprox_eq_zero _ _ (le_of_not_gt (mt (hQ q).mpr hq))]

private theorem radialExcess_mono
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {y : E} {L : ℝ}
    (hSub : ball y L ⊆ U) :
    MonotoneOn (fun r ↦ Real.exp (((‖y‖ + L) / 2) * r) / r ^ 2 *
      (surfaceVarifoldMass W).real (ball y r) -
      (surfaceVarifoldMass (radialWeight W y)).real (ball y r) / L ^ 4) (Ioc 0 L) := by
  let := hW.1
  let := radialWeight_finite W y
  intro r hr s hs hrs
  refine le_of_tendsto_of_tendsto
    (((radialExcess_cutoff_limit W y hr.1).const_mul _).sub
      ((radialExcess_cutoff_limit (radialWeight W y) y hr.1).div_const _))
    (((radialExcess_cutoff_limit W y hs.1).const_mul _).sub
      ((radialExcess_cutoff_limit (radialWeight W y) y hs.1).div_const _)) ?_
  exact Eventually.of_forall fun n ↦ radialExcess_cutoff_mono hW hSub
    (contDiff_radialCutoffApprox n) (radialCutoffApprox_nonneg n)
    (radialCutoffApprox_antitone n) (radialCutoffApprox_eq_zero n) hr hs hrs

/-- The corrected area ratio controls the full integral of squared normal
displacement up to the outer radius of the open region of stationarity. -/
public theorem IsWeakStaticSurfaceShrinkerOn.radialExcess_le
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {y : E} {L d : ℝ}
    (hSub : ball y L ⊆ U) (hL : 0 < L)
    (hd : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real (ball y r) /
      (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 d)) :
    (∫ q in Prod.fst ⁻¹' ball y L, ‖(q.1 - y) - q.2.val (q.1 - y)‖ ^ 2 ∂W) ≤
      (Real.exp (((‖y‖ + L) / 2) * L) / L ^ 2 *
        (surfaceVarifoldMass W).real (ball y L) - Real.pi * d) * L ^ 4 := by
  let := hW.1
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let μ := surfaceVarifoldMass W
  let ν := surfaceVarifoldMass (radialWeight W y)
  let k := (‖y‖ + L) / 2
  change (∫ q in Prod.fst ⁻¹' ball y L, radialSq y q ∂W) ≤ _
  rw [← radialWeight_ball, ← div_le_iff₀ (by positivity : 0 < L ^ 4),
    le_sub_comm]
  have ht := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have he : Tendsto (fun r : ℝ ↦ Real.exp (k * r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ht.const_mul k).rexp
  have hl := (he.mul (hd.const_mul Real.pi)).sub
    ((((ht.pow 2).mul_const (μ.real (ball y L))).div_const (L ^ 4)))
  simp only [one_mul, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT hL] with r hr
  have h := radialExcess_mono hW hSub ⟨hr.1, hr.2.le⟩ ⟨hL, le_rfl⟩ hr.2.le
  refine le_trans ?_ h
  have hp := hr.1
  apply sub_le_sub
  · change Real.exp (k * r) * (Real.pi * (μ.real (ball y r) / (Real.pi * r ^ 2))) ≤
      Real.exp (k * r) / r ^ 2 * μ.real (ball y r)
    apply le_of_eq
    field_simp
  · exact div_le_div_of_nonneg_right ((radialWeight_ball_le W y r).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (ball_subset_ball hr.2.le)
        measure_ball_lt_top.ne) (sq_nonneg _))) (by positivity)

/-- An almost-unit upper area bound and density at least one suffice. The
constant is uniform even when the drift is large, by the crude mass bound. -/
public theorem IsWeakStaticSurfaceShrinkerOn.radialExcess_le_of_mass_le
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {y : E} {L d η : ℝ}
    (hSub : ball y L ⊆ U) (hL : 0 < L)
    (hd : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real (ball y r) /
      (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 d)) (hd₁ : 1 ≤ d) (hη : 0 ≤ η)
    (hm : (surfaceVarifoldMass W).real (ball y L) ≤ Real.pi * (1 + η) * L ^ 2) :
    (∫ q in Prod.fst ⁻¹' ball y L, ‖(q.1 - y) - q.2.val (q.1 - y)‖ ^ 2 ∂W) ≤
      2 * Real.pi * L ^ 4 * (η + L * (‖y‖ + L)) := by
  let t := L * (‖y‖ + L)
  have ht : 0 ≤ t := by unfold t; positivity
  have hfin := hW.1
  by_cases ht' : 1 ≤ t
  · change (∫ q in Prod.fst ⁻¹' ball y L, radialSq y q ∂W) ≤ _
    rw [← radialWeight_ball]
    refine (radialWeight_ball_le W y L).trans
      ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_)
    calc
      _ = Real.pi * L ^ 4 * (1 + η) := by ring
      _ ≤ Real.pi * L ^ 4 * (2 * (η + t)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by unfold t; ring
  have he : Real.exp (t / 2) - 1 ≤ t := by
    have ha := Real.abs_exp_sub_one_le (x := t / 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ t / 2)] at ha
    linarith [le_abs_self (Real.exp (t / 2) - 1)]
  refine (hW.radialExcess_le hSub hL hd).trans ?_
  rw [show (‖y‖ + L) / 2 * L = t / 2 by unfold t; ring]
  calc
    _ ≤ (Real.exp (t / 2) / L ^ 2 * (Real.pi * (1 + η) * L ^ 2) - Real.pi * d) *
        L ^ 4 := by gcongr
    _ = Real.pi * L ^ 4 * (Real.exp (t / 2) * (1 + η) - d) := by
      field_simp
    _ ≤ Real.pi * L ^ 4 * (2 * (η + t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right (show Real.exp (t / 2) ≤ 2 by linarith) hη]
    _ = _ := by unfold t; ring

end LeanGeometry.Ilmanen1995
