module

public import LeanGeometry.Ilmanen1995.WeakComponentLimit
public import LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local radial monotonicity for weak static shrinkers on open sets -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Differential inequality for a smooth radial cutoff supported in a closed
ball inside the open region where the weak static shrinker identity holds. -/
public theorem IsWeakStaticSurfaceShrinkerOn.radialCutoffMass_deriv_lower
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) (y : E)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ s, 0 ≤ φ s)
    (hMono : Antitone φ) (hSupp : ∀ s ≥ 1, φ s = 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hSub : Metric.closedBall y r ⊆ U) :
    2 * weakShrinkerRadialCutoffMass W y φ r -
      r * deriv (weakShrinkerRadialCutoffMass W y φ) r ≤
      ((‖y‖ + R) / 2) * r * weakShrinkerRadialCutoffMass W y φ r := by
  let := hW.1
  let Q (x : E) := ‖x - y‖ ^ 2 / r ^ 2
  let ζ := φ ∘ Q
  let Y (x : E) := ζ x • (x - y)
  let A (q : SurfaceVarifoldPoint E) := ζ q.1
  let d (q : SurfaceVarifoldPoint E) := -(2 / r) * Q q.1 * deriv φ (Q q.1)
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.closedBall y r
  let k := (‖y‖ + R) / 2
  have hζ : ContDiff ℝ 1 ζ := by
    have hQ : ContDiff ℝ 1 Q :=
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)
    exact hφ.comp hQ
  have hY : ContDiff ℝ 1 Y := hζ.smul (contDiff_id.sub contDiff_const)
  have hQoutside (x : E) (hx : x ∉ Metric.closedBall y r) : 1 < Q x := by
    have h := lt_of_not_ge (fun h ↦ hx (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h))
    unfold Q
    exact (lt_div_iff₀ (sq_pos_of_pos hr)).mpr
      (by simpa only [one_mul] using (sq_lt_sq₀ hr.le (norm_nonneg _)).2 h)
  have hζoutside (x : E) (hx : x ∉ Metric.closedBall y r) : ζ x = 0 :=
    hSupp _ (hQoutside x hx).le
  have hYzero (x : E) (hx : x ∉ Metric.closedBall y r) : Y x = 0 := by
    simp only [Y, hζoutside x hx, zero_smul]
  have hYc : HasCompactSupport Y :=
    compactSupport_of_zero_outside (isCompact_closedBall y r) hYzero
  have hYsupp : tsupport Y ⊆ U :=
    (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hYzero x h))
      Metric.isClosed_closedBall).trans hSub
  have hK : IsCompact K :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hAi : Integrable A W := (hζ.continuous.comp continuous_fst).integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK (fun q hq ↦ hζoutside q.1 hq))
  have hQc : Continuous Q := (continuous_id.sub continuous_const).norm.pow 2 |>.div_const _
  have hdC : Continuous d :=
    (continuous_const.mul (hQc.comp continuous_fst)).mul
      (hφ.continuous_deriv_one.comp (hQc.comp continuous_fst))
  have hdI : Integrable d W := hdC.integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK (fun q hq ↦ by
      have hEv : φ =ᶠ[𝓝 (Q q.1)] fun _ ↦ (0 : ℝ) :=
        (show ∀ᶠ z in 𝓝 (Q q.1), 1 < z from Ioi_mem_nhds (hQoutside q.1 hq)).mono
          (fun s hs ↦ hSupp s hs.le)
      simp only [d, hEv.deriv_eq, deriv_const, mul_zero]))
  have hDi := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hYc) (μ := W)
  have hWi := (continuous_surfaceVarifoldDriftTest hY.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDriftTest hYc) (μ := W)
  have hD (q : SurfaceVarifoldPoint E) :
      2 * A q - r * d q ≤ surfaceVarifoldDivergence Y q := by
    let w := q.1 - y
    have hNorm : ‖q.2.val w‖ ≤ ‖w‖ := by
      obtain ⟨L, _, hL⟩ := q.2.property
      rw [← hL]
      exact L.norm_starProjection_apply_le _
    have hInner : ⟪w, q.2.val w⟫_ℝ ≤ ‖w‖ ^ 2 :=
      (real_inner_le_norm w (q.2.val w)).trans
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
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
    rw [← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hInner hProd)
  have hWpoint (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDriftTest Y q ≤ (‖y‖ + R) * r * A q := by
    by_cases hq : q ∈ K
    · have hr' : ‖q.1 - y‖ ≤ r := by
        simpa only [K, mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hq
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
  have hDint : (∫ q, 2 * A q - r * d q ∂W) ≤ surfaceVarifoldFirstVariation W Y :=
    integral_mono ((hAi.const_mul 2).sub (hdI.const_mul r)) hDi hD
  have hWint := integral_mono hWi (hAi.const_mul ((‖y‖ + R) * r)) hWpoint
  have hIdent := hW.2 Y hY hYc hYsupp
  change surfaceVarifoldFirstVariation W Y = _ at hIdent
  rw [integral_sub (hAi.const_mul 2) (hdI.const_mul r), integral_const_mul, integral_const_mul]
    at hDint
  rw [integral_const_mul] at hWint
  have hDerivative := (hasDerivAt_weakShrinkerRadialCutoffMass W y hφ hSupp hr).deriv
  change deriv (weakShrinkerRadialCutoffMass W y φ) r = ∫ q, d q ∂W at hDerivative
  rw [hDerivative]
  change 2 * (∫ q, A q ∂W) - r * (∫ q, d q ∂W) ≤ k * r * (∫ q, A q ∂W)
  change (∫ q, surfaceVarifoldDriftTest Y q ∂W) ≤ ((‖y‖ + R) * r) * ∫ q, A q ∂W at hWint
  dsimp only [k]
  linarith only [hDint, hWint, hIdent]

/-- Exponentially corrected radial cutoff monotonicity on radii strictly below
an inner radius `r₀` whose open ball lies in `U`, with any outer bound `r₀ ≤ R`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.monotoneOn_radialCutoffMass
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) (y : E) {r₀ R : ℝ}
    (hSub : Metric.ball y r₀ ⊆ U) (hr₀ : r₀ ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ s, 0 ≤ φ s)
    (hMono : Antitone φ) (hSupp : ∀ s ≥ 1, φ s = 0) :
    MonotoneOn (fun r ↦ Real.exp (((‖y‖ + R) / 2) * r) / r ^ 2 *
      weakShrinkerRadialCutoffMass W y φ r) (Ioo 0 r₀) := by
  let := hW.1
  let k := (‖y‖ + R) / 2
  let M := weakShrinkerRadialCutoffMass W y φ
  let F (r : ℝ) := Real.exp (k * r) / r ^ 2 * M r
  have hD (r : ℝ) (hr : r ∈ Ioo 0 r₀) :
      HasDerivAt F (Real.exp (k * r) / r ^ 3 * (r * deriv M r + (k * r - 2) * M r)) r := by
    have hE : HasDerivAt (fun s ↦ Real.exp (k * s)) (Real.exp (k * r) * k) r := by
      have hh := (Real.hasDerivAt_exp (k * r)).comp r ((hasDerivAt_id r).const_mul k)
      simpa [Function.comp_def] using hh
    have hm := hasDerivAt_weakShrinkerRadialCutoffMass W y hφ hSupp hr.1
    have hm' : HasDerivAt M (deriv M r) r := hm.differentiableAt.hasDerivAt
    refine ((hE.div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.1.ne')).mul hm').congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp [hr.1.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hD r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioo 0 r₀ := interior_subset hr
    rw [(hD r hr').deriv]
    apply mul_nonneg (by positivity [hr'.1])
    have h := hW.radialCutoffMass_deriv_lower y hφ hφ₀ hMono hSupp hr'.1
      (hr'.2.le.trans hr₀) ((Metric.closedBall_subset_ball hr'.2).trans hSub)
    change 2 * M r - r * deriv M r ≤ k * r * M r at h
    linarith only [h]

/-- Local open-ball area-ratio monotonicity on `(0, r₀)` whenever `B_{r₀}(y) ⊆ U`
and `r₀ ≤ R`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.monotoneOn_ball_area_ratio
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) (y : E) {r₀ R : ℝ}
    (hSub : Metric.ball y r₀ ⊆ U) (hr₀ : r₀ ≤ R) :
    MonotoneOn (fun r ↦ ENNReal.ofReal (Real.exp (((‖y‖ + R) / 2) * r) / r ^ 2) *
      surfaceVarifoldMass W (Metric.ball y r)) (Ioo 0 r₀) := by
  let := hW.1
  intro r hr s hs hrs
  dsimp only
  rw [← iSup_radialCutoffApprox_mass W y hr.1, ← iSup_radialCutoffApprox_mass W y hs.1,
    ENNReal.mul_iSup, ENNReal.mul_iSup]
  apply iSup_mono
  intro n
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (hW.monotoneOn_radialCutoffMass y hSub hr₀
      (contDiff_radialCutoffApprox n) (radialCutoffApprox_nonneg n)
      (radialCutoffApprox_antitone n) (radialCutoffApprox_eq_zero n) hr hs hrs)

/-- Real-valued corrected ball ratio monotonicity on `(0, r₀)` whenever
`B_{r₀}(x) ⊆ U` and `r₀ ≤ 1`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.corrected_ratio_mono
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {x : E} {r₀ : ℝ}
    (hSub : Metric.ball x r₀ ⊆ U) (hr₀ : r₀ ≤ 1) :
    MonotoneOn (fun r : ℝ ↦ Real.exp (((‖x‖ + 1) / 2) * r) *
      ((surfaceVarifoldMass W).real (Metric.ball x r) / (Real.pi * r ^ 2))) (Ioo 0 r₀) := by
  let := hW.1
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let F (r : ℝ) := ENNReal.ofReal (Real.exp (((‖x‖ + 1) / 2) * r) / r ^ 2) * μ (Metric.ball x r)
  have he (r : ℝ) :
      Real.exp (((‖x‖ + 1) / 2) * r) * (μ.real (Metric.ball x r) / (Real.pi * r ^ 2)) =
        (F r).toReal / Real.pi := by
    rw [show F r = _ from rfl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      measureReal_def]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  intro r hr s hs hrs
  change Real.exp _ * (μ.real _ / _) ≤ Real.exp _ * (μ.real _ / _)
  rw [he, he]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (hW.monotoneOn_ball_area_ratio x hSub hr₀ hr hs hrs)) Real.pi_pos.le

/-- Finite-scale density lower bound inside an admissible ball `B_{r₀}(x) ⊆ U`
with `r₀ ≤ 1`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.density_le_corrected_ratio
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {x : E} {r₀ d : ℝ}
    (hSub : Metric.ball x r₀ ⊆ U) (hr₀ : r₀ ≤ 1)
    (hd : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real
      (Metric.ball x r) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 d))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) r₀) :
    d ≤ Real.exp (((‖x‖ + 1) / 2) * r) * ((surfaceVarifoldMass W).real
      (Metric.ball x r) / (Real.pi * r ^ 2)) := by
  have ht : Tendsto (fun s : ℝ ↦ Real.exp (((‖x‖ + 1) / 2) * s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul ((‖x‖ + 1) / 2)).rexp
  simpa only [one_mul] using le_of_tendsto (ht.mul hd)
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), _ from
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr.1)).mono fun _ hs ↦
        hW.corrected_ratio_mono hSub hr₀ ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2.le)

/-- Joint upper density control around any interior point `x` of the region `U`
where `W` satisfies the weak static shrinker identity. -/
public theorem IsWeakStaticSurfaceShrinkerOn.eventually_ratio_lt
    {W : Measure (SurfaceVarifoldPoint E)} {U : Set E}
    (hW : IsWeakStaticSurfaceShrinkerOn W U) {x : E} (hU : U ∈ 𝓝 x)
    {d b : ℝ}
    (hd : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x r) /
      (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 d)) (hb : d < b) :
    ∀ᶠ z in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), (surfaceVarifoldMass W).real (Metric.ball z.1 z.2) /
      (Real.pi * z.2 ^ 2) < b := by
  let := hW.1
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ := min δ 1
  have hr₀ : 0 < r₀ := lt_min hδ zero_lt_one
  have hr₀1 : r₀ ≤ 1 := min_le_right _ _
  have hr₀U : Metric.ball x r₀ ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hδU
  have ht : Tendsto (fun s : ℝ ↦ Real.exp (((‖x‖ + 1) / 2) * s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul ((‖x‖ + 1) / 2)).rexp
  obtain ⟨r, hr, hb'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr₀)).and
    ((ht.mul hd).eventually_lt_const (by rwa [one_mul] : 1 * d < b))).exists
  let s (y : E) := r - dist y x
  let s₀ (y : E) := r₀ - dist y x
  have hs : Continuous s := continuous_const.sub (continuous_id.dist continuous_const)
  have hsx : s x = r := by simp [s]
  let f (y : E) := Real.exp (((‖y‖ + 1) / 2) * s y) *
    (μ.real (Metric.ball x r) / (Real.pi * (s y) ^ 2))
  have hf : ContinuousAt f x := by
    have hn : Real.pi * (s x) ^ 2 ≠ 0 := by
      rw [hsx]; exact (mul_pos Real.pi_pos (sq_pos_of_pos hr.1)).ne'
    exact (((continuous_norm.add continuous_const).div_const _ |>.mul hs).rexp.continuousAt).mul
      (continuousAt_const.div (continuousAt_const.mul (hs.continuousAt.pow _)) hn)
  have hfb : f x < b := by unfold f; rw [hsx]; exact hb'
  have ht' : Tendsto (fun z : E × ℝ ↦ s z.1 - z.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 r) := by
    simpa only [hsx, sub_zero, comp_apply] using
      (((hs.continuousAt (x := x)).tendsto.comp tendsto_fst).sub
        (tendsto_snd.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)))
  filter_upwards [ht'.eventually (lt_mem_nhds hr.1),
    tendsto_snd.eventually (eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))),
    tendsto_fst.eventually (hs.continuousAt.eventually (isOpen_Ioo.mem_nhds (hsx.symm ▸ hr))),
    tendsto_fst.eventually (hf.eventually (gt_mem_nhds hfb))] with ⟨y, t⟩ hyt ht_pos hy hfy
  have ht'' : 0 < t := ht_pos
  have hts : t < s y := sub_pos.mp hyt
  have hsy : s y ∈ Ioo (0 : ℝ) r₀ := hy
  have hss₀ : s y < s₀ y := by dsimp [s, s₀]; linarith [hr.2]
  have hs₀1 : s₀ y ≤ 1 := by dsimp [s₀]; linarith [dist_nonneg (x := y) (y := x), hr₀1]
  have hs₀U : Metric.ball y (s₀ y) ⊆ U := by
    refine (fun z hz ↦ ?_)
    apply hr₀U
    rw [Metric.mem_ball] at hz ⊢
    exact (dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp hz)
  apply lt_of_le_of_lt ((le_mul_of_one_le_left (div_nonneg measureReal_nonneg (by positivity) :
    0 ≤ μ.real (Metric.ball y t) / (Real.pi * t ^ 2)) (Real.one_le_exp_iff.mpr (by positivity :
      0 ≤ ((‖y‖ + 1) / 2) * t))).trans
      (hW.corrected_ratio_mono hs₀U hs₀1 ⟨ht'', hts.trans hss₀⟩ ⟨hsy.1, hss₀⟩ hts.le))
  have hsub : Metric.ball y (s y) ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact (dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp hz)
  refine lt_of_le_of_lt ?_ (show f y < b from hfy)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (measureReal_mono hsub measure_ball_lt_top.ne) (by positivity)) (Real.exp_pos _).le

end LeanGeometry.Ilmanen1995
