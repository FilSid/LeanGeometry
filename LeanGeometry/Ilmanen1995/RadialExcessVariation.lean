module

public import LeanGeometry.Ilmanen1995.RadialExcess
import LeanGeometry.Ilmanen1995.SmoothRadialCutoff
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.RadialExcess
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A negative radial test for the squared normal displacement

Ilmanen (1995), p. 23, (23). Smooth the inverse cube on scale `τ`.
Outside the ball of radius `4τ` the tangential divergence dominates
half the weight. The remaining integrated error tends to zero under
quadratic mass control.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

private theorem neg_profile_deriv {χ : ℝ → ℝ} {t τ : ℝ}
    (hχ : DifferentiableAt ℝ χ t) (ht : 0 ≤ t) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ -(χ s / (Real.sqrt (s+τ^2))^3))
      (-(deriv χ t) / (Real.sqrt (t+τ^2))^3 +
        3 * (χ t / (Real.sqrt (t+τ^2))^3) / (2 * (Real.sqrt (t+τ^2))^2)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s + τ^2) 1 t := (hasDerivAt_id' t).add_const _
  have hp : 0 < Real.sqrt (t+τ^2) := by positivity
  have hs := (hd.sqrt (by positivity)).pow 3
  convert (hχ.hasDerivAt.div hs (pow_ne_zero _ hp.ne')).neg using 1
  norm_num
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem neg_radial_divergence {χ : ℝ → ℝ} {τ : ℝ} (p : E)
    (hχ : ContDiff ℝ 1 χ) (hd : ∀ t, deriv χ t ≤ 0) (hτ : 0 < τ)
    (q : SurfaceVarifoldPoint E) :
    let w := fun x ↦ χ (‖x-p‖^2) / (Real.sqrt (‖x-p‖^2 + τ^2))^3
    let Y := fun x ↦ -w x • (x-p)
    (-2) * w q.1 + 3 * w q.1 / (‖q.1-p‖^2 + τ^2) * ⟪q.1-p, q.2.val (q.1-p)⟫_ℝ ≤
      surfaceVarifoldDivergence Y q := by
  intro w Y
  let Q (x : E) := ‖x-p‖^2
  let f (s : ℝ) := -(χ s / (Real.sqrt (s+τ^2))^3)
  have hQ (x : E) : HasFDerivAt Q ((2:ℝ) • innerSL ℝ (x-p)) x := by
    convert ((hasFDerivAt_id x).sub_const p).norm_sq using 1
    · rfl
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      smul_eq_mul, id_eq, nsmul_eq_mul, Nat.cast_ofNat]
  have hf (x : E) := (neg_profile_deriv (hχ.differentiable_one (Q x))
    (sq_nonneg _) hτ).comp_hasFDerivAt x (hQ x)
  have hζ : Differentiable ℝ (f ∘ Q) := fun x ↦ (hf x).differentiableAt
  have hn : 0 ≤ ⟪q.1-p, q.2.val (q.1-p)⟫_ℝ := by
    obtain ⟨L, _, hL⟩ := q.2.property
    rw [← hL, real_inner_comm]
    exact (sq_nonneg _).trans_eq (L.re_inner_starProjection_eq_normSq (q.1-p)).symm
  change _ ≤ surfaceVarifoldDivergence (fun x ↦ (f ∘ Q) x • (x-p)) q
  rw [surfaceVarifoldDivergence_smul_displacement hζ, (hf q.1).fderiv]
  have hp : 0 < Q q.1 + τ^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sq_sqrt hp.le]
  have hneg := mul_nonneg (div_nonneg (neg_nonneg.mpr (hd (Q q.1)))
    (pow_nonneg (Real.sqrt_nonneg (Q q.1 + τ^2)) 3)) hn
  simp only [w, f, comp_apply, Q, div_eq_mul_inv, mul_inv_rev] at hneg ⊢
  linarith only [hneg]

private theorem radial_error_pointwise {p : E} {R τ : ℝ} (hτ : 0 < τ)
    {w : E → ℝ} {Y : E → E} (q : SurfaceVarifoldPoint E)
    (hw : 0 ≤ w q.1) (hsmall : w q.1 * ‖q.1-p‖^2 ≤ 1/τ)
    (hinside : q.1 ∈ ball p (R/2) → 1/R^3 ≤ w q.1)
    (hslope : w q.1 ≠ 0 → ‖(q.1-p) - q.2.val (q.1-p)‖ ≤ (1/4)*‖q.1-p‖)
    (hd : (-2) * w q.1 + 3*w q.1 / (‖q.1-p‖^2 + τ^2) * ⟪q.1-p, q.2.val (q.1-p)⟫_ℝ ≤
      surfaceVarifoldDivergence Y q) :
    (Prod.fst ⁻¹' ball p (R/2)).indicator (fun v ↦ radialSq p v / (4*R^3)) q ≤
      radialSq p q * (surfaceVarifoldDivergence Y q - w q.1 / 4) +
        (Prod.fst ⁻¹' ball p (4*τ)).indicator (fun _ ↦ 3/τ) q := by
  have hn : 0 ≤ radialSq p q := sq_nonneg _
  have hl : (Prod.fst ⁻¹' ball p (R/2)).indicator (fun v ↦ radialSq p v / (4*R^3)) q ≤
      radialSq p q * (w q.1/4) := by
    by_cases h : q.1 ∈ ball p (R/2)
    · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' ball p (R/2) from h)]
      calc
        _ = radialSq p q * ((1/R^3)/4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hinside h) (by norm_num)) hn
    rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' ball p (R/2) from h)]
    positivity
  apply hl.trans
  have hs : w q.1 * radialSq p q ≤ w q.1 * ‖q.1-p‖^2 / 16 := by
    by_cases hz : w q.1 = 0
    · rw [hz, zero_mul, zero_mul, zero_div]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hslope hz) 2
    unfold radialSq
    linarith only [mul_le_mul_of_nonneg_left hsq hw]
  have he := radialSq_eq p q
  have hp : 0 < ‖q.1-p‖^2 + τ^2 := by positivity
  by_cases h : q.1 ∈ ball p (4*τ)
  · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' ball p (4*τ) from h)]
    have ha : 0 ≤ 3*w q.1 / (‖q.1-p‖^2 + τ^2) * ⟪q.1-p, q.2.val (q.1-p)⟫_ℝ := by
      rw [div_mul_eq_mul_div]
      apply div_nonneg _ hp.le
      linarith only [hs, congrArg (w q.1 * ·) he, mul_nonneg hw hn]
    have hlow : -2*w q.1 ≤ surfaceVarifoldDivergence Y q := by linarith only [ha, hd]
    linarith only [mul_le_mul_of_nonneg_left hlow hn, hsmall, hs, one_div_pos.mpr hτ,
      show 3/τ = 3*(1/τ) by ring]
  rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' ball p (4*τ) from h), add_zero]
  have hr : 4*τ ≤ ‖q.1-p‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using h
  have ha : 5*w q.1/2 ≤ 3*w q.1 / (‖q.1-p‖^2 + τ^2) * ⟪q.1-p, q.2.val (q.1-p)⟫_ℝ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    have hsq := pow_le_pow_left₀ (by positivity) hr 2
    linarith only [mul_le_mul_of_nonneg_left hsq hw, hs, congrArg (w q.1 * ·) he,
      mul_nonneg hw (sq_nonneg τ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [ha, hd]) hn

private theorem exists_negative_radial_test (p : E) {R τ : ℝ} (hτ : 0 < τ) (hr : 4*τ ≤ R) :
    ∃ (Y : E → E) (w : E → ℝ), ContDiff ℝ 1 Y ∧ Continuous w ∧
      HasCompactSupport Y ∧ HasCompactSupport w ∧ tsupport Y ⊆ ball p R ∧ tsupport w ⊆ ball p R ∧
      (∀ x, 0 ≤ w x) ∧ (∀ x, ‖Y x‖ ≤ w x * ‖x-p‖) ∧ (∀ x, w x * ‖x-p‖^4 ≤ R) ∧
      ∀ q : SurfaceVarifoldPoint E,
        (q.1 ∈ ball p R → ‖(q.1-p) - q.2.val (q.1-p)‖ ≤ (1/4)*‖q.1-p‖) →
        (Prod.fst ⁻¹' ball p (R/2)).indicator (fun v ↦ radialSq p v / (4*R^3)) q ≤
          radialSq p q * (surfaceVarifoldDivergence Y q - w q.1 / 4) +
            (Prod.fst ⁻¹' ball p (4*τ)).indicator (fun _ ↦ 3/τ) q := by
  have hR : 0 < R := by linarith
  obtain ⟨χ, hχ, hχ01, h1, h0, hd⟩ := exists_smooth_antitone_cutoff
    (show (R/2)^2 < (3*R/4)^2 from (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith))
  let Q (x : E) := ‖x-p‖^2
  let u (x : E) := Real.sqrt (Q x + τ^2)
  let w (x : E) := χ (Q x) / (u x)^3
  let Y (x : E) := -w x • (x-p)
  have hq (x) : 0 ≤ Q x := sq_nonneg _
  have hu (x) : 0 < u x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hq x) (by positivity))
  have hu2 (x) : (u x)^2 = Q x + τ^2 := Real.sq_sqrt (add_nonneg (hq x) (sq_nonneg _))
  have hur (x) : ‖x-p‖ ≤ u x := (sq_le_sq₀ (norm_nonneg _) (hu x).le).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hu2 x).symm)
  have hut (x) : τ ≤ u x := (sq_le_sq₀ hτ.le (hu x).le).mp
    ((le_add_of_nonneg_left (hq x)).trans_eq (hu2 x).symm)
  have hQ : ContDiff ℝ 1 Q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hU : ContDiff ℝ 1 u := (hQ.add contDiff_const).sqrt fun x ↦
    (add_pos_of_nonneg_of_pos (hq x) (sq_pos_of_pos hτ)).ne'
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hw : ContDiff ℝ 1 w := (hχ'.comp hQ).div (hU.pow 3) fun x ↦ pow_ne_zero _ (hu x).ne'
  have hw0 (x) : 0 ≤ w x := div_nonneg (hχ01 _).1 (pow_nonneg (hu x).le _)
  have hw1 (x) : w x * (u x)^3 ≤ 1 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 (hu x).ne')).trans_le (hχ01 _).2
  have hz (x) (hx : x ∉ closedBall p (3*R/4)) : w x = 0 := by
    have hn : 3*R/4 < ‖x-p‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hx
    unfold w
    rw [h0 _ (pow_le_pow_left₀ (by positivity) hn.le 2), zero_div]
  have hYs (x) (hx : x ∉ closedBall p (3*R/4)) : Y x = 0 := by simp [Y, hz x hx]
  have hsub : closedBall p (3*R/4) ⊆ ball p R := closedBall_subset_ball (by linarith)
  have hwsub : tsupport w ⊆ ball p R :=
    (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hz x h)) isClosed_closedBall).trans hsub
  refine ⟨Y, w, hw.neg.smul (contDiff_id.sub contDiff_const), hw.continuous,
    compactSupport_of_zero_outside (isCompact_closedBall _ _) hYs,
    compactSupport_of_zero_outside (isCompact_closedBall _ _) hz,
    (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hYs x h))
      isClosed_closedBall).trans hsub, hwsub, hw0, ?_, ?_, ?_⟩
  · intro x
    simp only [Y, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (hw0 x), le_refl]
  · intro x
    by_cases hx : w x = 0
    · rw [hx, zero_mul]; exact hR.le
    have hxr : ‖x-p‖ < R := (dist_eq_norm _ _).symm.trans_lt
      (mem_ball.mp (hwsub (subset_closure hx)))
    rw [pow_succ, ← mul_assoc]
    have hbound := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hur x) 3)
      (hw0 x)).trans (hw1 x)
    exact (mul_le_of_le_one_left (norm_nonneg _) hbound).trans hxr.le
  intro q hs
  refine radial_error_pointwise hτ q (hw0 _) ?_ ?_
    (fun h ↦ hs (hwsub (subset_closure h))) (neg_radial_divergence p hχ' hd hτ q)
  · rw [le_div_iff₀ hτ, mul_assoc]
    have he : ‖q.1-p‖^2 * τ ≤ (u q.1)^3 := by
      rw [pow_succ (u q.1) 2]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hur _) _) (hut _) hτ.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left he (hw0 _)).trans (hw1 _)
  · intro hx
    have hx' : ‖q.1-p‖ < R/2 := (dist_eq_norm _ _).symm.trans_lt (mem_ball.mp hx)
    have hq' : Q q.1 ≤ (R/2)^2 := pow_le_pow_left₀ (norm_nonneg _) hx'.le _
    have hu' : u q.1 ≤ R := by
      apply (sq_le_sq₀ (hu _).le hR.le).mp
      rw [hu2]
      linarith only [hq', pow_le_pow_left₀ (by positivity) hr 2, sq_nonneg R]
    unfold w
    rw [h1 _ hq']
    exact one_div_le_one_div_of_le (pow_pos (hu _) _) (pow_le_pow_left₀ (hu _).le hu' _)

variable [MeasurableSpace E] [BorelSpace E]

/-- For a varifold whose radial chords are almost tangent, the weighted
first variation estimate controls the unweighted normal error. The integral
on the right in the hypothesis uses precisely the original varifold. -/
public theorem integral_radialExcess_le_of_weighted_variation
    {V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V]
    {p : E} {R β : ℝ} (hR : 0 < R)
    (harea : ∀ r ∈ Ioc (0:ℝ) R, (surfaceVarifoldMass V).real (ball p r) ≤ Real.pi*2*r^2)
    (hs : ∀ᵐ q ∂V, q.1 ∈ ball p R → ‖(q.1-p)-q.2.val (q.1-p)‖ ≤ (1/4)*‖q.1-p‖)
    (hvar : ∀ (Y : E → E) (w : E → ℝ), ContDiff ℝ 1 Y → Continuous w →
      HasCompactSupport Y → HasCompactSupport w → tsupport Y ⊆ ball p R → tsupport w ⊆ ball p R →
      (∀ x, 0 ≤ w x) → (∀ x, ‖Y x‖ ≤ w x * ‖x-p‖) → (∀ x, w x * ‖x-p‖^4 ≤ R) →
      (∫ q, ‖(q.1-p)-q.2.val (q.1-p)‖^2 *
        (surfaceVarifoldDivergence Y q - w q.1 / 4) ∂V) ≤ 1156 * R * β) :
    (∫ q in Prod.fst ⁻¹' ball p (R/2), ‖(q.1-p)-q.2.val (q.1-p)‖^2 ∂V) ≤
      4624 * R^4 * β := by
  let B (r : ℝ) : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' ball p r
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' closedBall p R
  have hK : IsCompact K :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hsub {r : ℝ} (hr : r ≤ R) : B r ⊆ K :=
    preimage_mono ((ball_subset_ball hr).trans ball_subset_closedBall)
  have hm (r) : MeasurableSet (B r) := measurable_fst measurableSet_ball
  have hmain : Integrable ((B (R/2)).indicator (fun v ↦ radialSq p v / (4*R^3))) V :=
    (integrable_indicator_iff (hm _)).mpr
      ((((radialSq_cont p).div_const _).continuousOn.integrableOn_compact hK).mono_set
        (hsub (half_le_self hR.le)))
  have hlim : Tendsto (fun τ : ℝ ↦ 1156 * R * β + 96*Real.pi*τ) (𝓝[>] 0)
      (𝓝 (1156 * R * β)) := by
    have hc : Continuous (fun τ : ℝ ↦ 1156 * R * β + 96*Real.pi*τ) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa only [mul_zero, add_zero] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  suffices h : (∫ q in B (R/2), radialSq p q ∂V) / (4*R^3) ≤ 1156 * R * β by
    exact ((div_le_iff₀ (by positivity : 0 < 4*R^3)).mp h).trans_eq (by ring)
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show 0 < R/4 by positivity)] with τ hτ
  have ht := hτ.1
  have hr : 4*τ ≤ R := by linarith only [hτ.2]
  obtain ⟨Y, w, hd, hc, hy, hw, hsy, hsw, h0, h1, h2, hpoint⟩ :=
    exists_negative_radial_test p ht hr
  let F (q : SurfaceVarifoldPoint E) :=
    radialSq p q * (surfaceVarifoldDivergence Y q - w q.1 / 4)
  have hFc : Continuous F := (radialSq_cont p).mul
    ((continuous_surfaceVarifoldDivergence hd).sub ((hc.comp continuous_fst).div_const _))
  have hFi : Integrable F V := by
    apply hFc.integrable_of_hasCompactSupport
    apply compactSupport_of_zero_outside hK
    intro q hq
    have hn : q.1 ∉ ball p R := fun h ↦ hq (ball_subset_closedBall h)
    have hy' : q.1 ∉ tsupport Y := fun h ↦ hn (hsy h)
    have hw' : w q.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hsw h))
    simp only [F, surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hy', hw',
      zero_div, sub_zero, mul_zero]
  have hi : Integrable ((B (4*τ)).indicator (fun _ ↦ 3/τ)) V :=
    (integrable_indicator_iff (hm _)).mpr (integrableOn_const
      ((measure_mono (hsub hr)).trans_lt hK.measure_lt_top).ne)
  have hle := integral_mono_ae hmain (hFi.add hi) (hs.mono fun q h ↦ hpoint q h)
  rw [integral_indicator (hm _), integral_div, integral_add' hFi hi,
    integral_indicator (hm _), setIntegral_const, smul_eq_mul] at hle
  refine hle.trans (add_le_add (hvar Y w hd hc hy hw hsy hsw h0 h1 h2) ?_)
  have hv := harea (4*τ) ⟨by positivity,hr⟩
  rw [measureReal_def, surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball] at hv
  exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 3/τ)).trans_eq
    (by field_simp; ring)

end LeanGeometry.Ilmanen1995
