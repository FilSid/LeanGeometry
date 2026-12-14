module

public import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
public import LeanGeometry.Ilmanen1995.ImmersedSurfaceAreaMultiplicity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two-dimensional critical curvature estimate

A compactly supported regularization of the inverse squared distance tests
first variation. The normal part of its derivative absorbs the mean curvature
pairing by a square, so the curvature cost is only quadratic.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasDerivAt_posPartSq (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (max 0 v) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    apply (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [max_eq_left hx.le]
  · rw [max_self, mul_zero]
    have hl : HasDerivWithinAt (fun v : ℝ ↦ (max 0 v) ^ 2) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun v hv ↦ by simp [max_eq_left (show v ≤ 0 from hv)]) self_mem_Iic
    have hr : HasDerivWithinAt (fun v : ℝ ↦ (max 0 v) ^ 2) 0 (Ici 0) 0 := by
      have hd : HasDerivAt (fun v : ℝ ↦ v ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      exact hd.hasDerivWithinAt.congr_of_mem
        (fun v hv ↦ by simp [max_eq_right (show 0 ≤ v from hv)]) self_mem_Ici
    simpa [Iic_union_Ici] using hl.union hr
  · rw [max_eq_right h.le]
    have hd : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp [max_eq_right hx.le]

private theorem contDiff_posPartSq : ContDiff ℝ 1 (fun v : ℝ ↦ (max 0 v) ^ 2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_posPartSq x).differentiableAt, ?_⟩
  have hd : deriv (fun v : ℝ ↦ (max 0 v) ^ 2) = fun x ↦ 2 * max 0 x :=
    funext fun x ↦ (hasDerivAt_posPartSq x).deriv
  rw [hd]
  exact continuous_const.mul (continuous_const.max continuous_id)

private noncomputable def densityBump (b q : ℝ) : ℝ := (max 0 (1 - q / b)) ^ 2

private noncomputable def densityBumpDeriv (b q : ℝ) : ℝ := -2 * max 0 (1 - q / b) / b

private noncomputable def densityProfile (a b q : ℝ) : ℝ := densityBump b q / (q + a)

private noncomputable def densityProfileDeriv (a b q : ℝ) : ℝ :=
  densityBumpDeriv b q / (q + a) - densityBump b q / (q + a)^2

private theorem hasDerivAt_densityProfile {a b q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    HasDerivAt (densityProfile a b) (densityProfileDeriv a b q) q := by
  have hb := (hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_id q).div_const b)
  have hp : HasDerivAt (densityBump b) (densityBumpDeriv b q) q := by
    change HasDerivAt ((fun v : ℝ ↦ (max 0 v)^2) ∘ (fun x : ℝ ↦ 1 - x/b)) _ q
    refine ((hasDerivAt_posPartSq (1 - q / b)).comp q hb).congr_deriv ?_
    unfold densityBumpDeriv
    ring
  have hqa : 0 < q + a := add_pos_of_nonneg_of_pos hq ha
  change HasDerivAt (fun t ↦ densityBump b t / (t+a)) _ q
  refine (hp.div ((hasDerivAt_id q).add_const a) hqa.ne').congr_deriv ?_
  simp only [densityProfileDeriv, id_eq, mul_one]
  field_simp [hqa.ne']

private theorem densityProfile_eq_zero {a b q : ℝ} (hb : 0 < b) (hq : b ≤ q) :
    densityProfile a b q = 0 ∧ densityProfileDeriv a b q = 0 := by
  have h : 1 ≤ q / b := (le_div_iff₀ hb).2 (by simpa using hq)
  simp [densityProfile, densityProfileDeriv, densityBump, densityBumpDeriv, max_eq_left (sub_nonpos.mpr h)]

private theorem densityProfile_square_le_neg_deriv {a b q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) :
    0 ≤ densityProfile a b q ∧ densityProfile a b q ^ 2 ≤ -densityProfileDeriv a b q := by
  have hqa : 0 < q + a := add_pos_of_nonneg_of_pos hq ha
  have hm₀ : 0 ≤ max 0 (1 - q / b) := le_max_left _ _
  have hm₁ : max 0 (1 - q / b) ≤ 1 := max_le (by norm_num) (sub_le_self 1 (div_nonneg hq hb.le))
  have hB₀ : 0 ≤ densityBump b q := sq_nonneg _
  have hB₁ : densityBump b q ≤ 1 := by
    exact (sq_le_sq₀ hm₀ zero_le_one).mpr hm₁ |>.trans_eq (by norm_num)
  have hd : densityBumpDeriv b q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hm₀) hb.le
  have hSq : densityBump b q ^ 2 ≤ densityBump b q := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hB₁ hB₀
  refine ⟨div_nonneg hB₀ hqa.le, ?_⟩
  unfold densityProfile densityProfileDeriv
  rw [div_pow]
  have hp := div_le_div_of_nonneg_right hSq (sq_nonneg (q + a))
  have hm := div_nonpos_of_nonpos_of_nonneg hd hqa.le
  linarith

private theorem densityProfile_core_lower {a b q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (hab : a ≤ b/2) :
    (if q < a then 1 / (8*a) else 0) - 4/b ≤
      2 * (densityProfile a b q + q * densityProfileDeriv a b q) := by
  have hqa : 0 < q + a := add_pos_of_nonneg_of_pos hq ha
  have hm : max 0 (1 - q/b) ≤ 1 := max_le (by norm_num) (sub_le_self 1 (div_nonneg hq hb.le))
  have hd₀ : -(2/b) ≤ densityBumpDeriv b q := by
    unfold densityBumpDeriv
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hd₁ : densityBumpDeriv b q ≤ 0 := by
    unfold densityBumpDeriv
    have hm₀ : 0 ≤ max 0 (1 - q/b) := le_max_left _ _
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  have ht : q/(q+a) ≤ 1 := (div_le_one hqa).2 (le_add_of_nonneg_right ha.le)
  have hOuter : -(4/b) ≤ 2 * (q/(q+a) * densityBumpDeriv b q) := by
    have h := mul_le_mul_of_nonpos_right ht hd₁
    simp only [one_mul] at h
    calc
      -(4/b) = 2 * (-(2/b)) := by ring
      _ ≤ 2 * densityBumpDeriv b q := by linarith
      _ ≤ _ := by linarith
  have hEq :
      2 * (densityProfile a b q + q * densityProfileDeriv a b q) =
        2 * a * densityBump b q / (q + a)^2 + 2 * (q/(q+a) * densityBumpDeriv b q) := by
    unfold densityProfile densityProfileDeriv
    field_simp [hqa.ne']
    ring
  rw [hEq]
  have hPos : 0 ≤ 2 * a * densityBump b q / (q + a)^2 := by
    unfold densityBump
    positivity
  by_cases hSmall : q < a
  · rw [ite_eq_left hSmall]
    have hCut : 1/2 ≤ max 0 (1 - q/b) := by
      suffices hh : q/b ≤ 1/2 by linarith only [hh, le_max_right 0 (1-q/b)]
      apply (div_le_iff₀ hb).2
      linarith
    have hCutSq : 1/4 ≤ densityBump b q := by
      have hh := (sq_le_sq₀ (by norm_num : 0 ≤ (1/2 : ℝ)) (le_max_left 0 _)).2 hCut
      dsimp only [densityBump]
      linarith
    have hDenom : (q+a)^2 ≤ (2*a)^2 := (sq_le_sq₀ hqa.le (by positivity)).2 (by linarith)
    have hLower : 1 / (8*a) ≤ 2 * a * densityBump b q / (q + a)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hqa)).2
      have h₁ := mul_le_mul_of_nonneg_left hDenom (by positivity : 0 ≤ 1/(8*a))
      have h₂ := mul_le_mul_of_nonneg_left hCutSq (by positivity : 0 ≤ 2*a)
      have he : (1 / (8 * a)) * (2*a)^2 = 2*a*(1/4) := by
        field_simp [ha.ne']
        ring
      exact h₁.trans (he.trans_le h₂)
    linarith
  · rw [ite_eq_right hSmall]
    linarith

private theorem curvature_square_lower {γ γ' H n pairing : ℝ}
    (hγ : 0 ≤ γ) (hγ' : γ^2 ≤ -γ') (hPairing : -H*n ≤ pairing) :
    -H^2/8 ≤ -2*γ'*n^2 + γ*pairing := by
  have h₁ := mul_le_mul_of_nonneg_left hPairing hγ
  have h₂ := mul_le_mul_of_nonneg_right hγ' (sq_nonneg n)
  nlinarith only [sq_nonneg (H - 4*γ*n), h₁, h₂]

private theorem surfaceVarifoldDivergence_smul_centered
    {ζ : E → ℝ} (hζ : Differentiable ℝ ζ) (y : E) (q : SurfaceVarifoldPoint E) :
    surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q =
      2 * ζ q.1 + fderiv ℝ ζ q.1 (q.2.val (q.1-y)) := by
  obtain ⟨L, hL, hP⟩ := q.2.property
  let P := L.orthogonalProjectionOnto.toLinearMap
  have hProj : L.subtype ∘ₗ P = q.2.val.toLinearMap := by rw [← hP]; rfl
  have hPId : P ∘ₗ L.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact L.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hTrace : LinearMap.trace ℝ E q.2.val.toLinearMap = 2 := by
    rw [← hProj, LinearMap.trace_comp_comm' P L.subtype, hPId, LinearMap.trace_id, hL]
    norm_num
  have hd : fderiv ℝ (fun x ↦ ζ x • (x-y)) q.1 =
      ζ q.1 • ContinuousLinearMap.id ℝ E + (fderiv ℝ ζ q.1).smulRight (q.1-y) := by
    have hSub : DifferentiableAt ℝ (fun x : E ↦ x-y) q.1 := differentiableAt_id.sub_const y
    have hSub' : fderiv ℝ (fun x : E ↦ x-y) q.1 = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id q.1).sub_const y).fderiv
    rw [fderiv_fun_smul (hζ q.1) hSub, hSub']
  have hRankOne : ((fderiv ℝ ζ q.1).smulRight (q.1-y)).toLinearMap ∘ₗ q.2.val.toLinearMap =
      ((fderiv ℝ ζ q.1).toLinearMap ∘ₗ q.2.val.toLinearMap).smulRight (q.1-y) := by ext v; rfl
  rw [surfaceVarifoldDivergence, hd]
  have hid : (ContinuousLinearMap.id ℝ E).toLinearMap = LinearMap.id := rfl
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    hid, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp,
    map_add, map_smul, hTrace, smul_eq_mul, hRankOne, LinearMap.trace_smulRight, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  ring

private theorem densityTest_pointwise (q : SurfaceVarifoldPoint E) (H y : E)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b/2)
    (hNormal : ⟪H, q.2.val (q.1-y)⟫_ℝ = 0) :
    let Q (x : E) := ‖x-y‖^2
    let Y (x : E) := densityProfile a b (Q x) • (x-y)
    (if Q q.1 < a then 1/(8*a) else 0) -
      (if Q q.1 < b then 4/b + ‖H‖^2/8 else 0) ≤
      surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ := by
  dsimp only
  let Q (x : E) := ‖x-y‖^2
  let ζ (x : E) := densityProfile a b (Q x)
  let w := q.1-y
  let N := w - q.2.val w
  have hQ (x : E) : HasFDerivAt Q ((2 : ℝ) • innerSL ℝ (x-y)) x := by
    convert ((hasFDerivAt_id x).sub_const y).norm_sq using 1 <;> simp [Q, id_eq, two_smul]
  have hζ (x : E) : HasFDerivAt ζ (densityProfileDeriv a b (Q x) • ((2 : ℝ) • innerSL ℝ (x-y))) x :=
    (hasDerivAt_densityProfile (b := b) (q := Q x) ha (sq_nonneg _)).comp_hasFDerivAt x (hQ x)
  have hDiv :
      surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q =
        2 * (densityProfile a b (Q q.1) + Q q.1 * densityProfileDeriv a b (Q q.1)) -
          2 * densityProfileDeriv a b (Q q.1) * ‖N‖^2 := by
    obtain ⟨L, _, hL⟩ := q.2.property
    have hInner : ⟪w, q.2.val w⟫_ℝ = ‖q.2.val w‖^2 := by
      rw [← hL]
      have hOrth := L.starProjection_inner_eq_zero w (L.starProjection w) (L.starProjection_apply_mem w)
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hOrth
      exact sub_eq_zero.mp hOrth
    have hPyth : Q q.1 = ‖N‖^2 + ‖q.2.val w‖^2 := by
      dsimp only [Q, N, w]
      rw [← hL, add_comm]
      simpa only [L.starProjection_orthogonal_val] using
        (Submodule.norm_sq_eq_add_norm_sq_starProjection (q.1-y) L)
    rw [surfaceVarifoldDivergence_smul_centered (fun x ↦ (hζ x).differentiableAt) y q, (hζ q.1).fderiv]
    change _ + (_ • ((2 : ℝ) • innerSL ℝ w)) (q.2.val w) = _
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, hInner, ζ]
    rw [hPyth]
    ring
  have hPair : ⟪H,w⟫_ℝ = ⟪H,N⟫_ℝ := by
    simp only [N, inner_sub_right, hNormal, sub_zero, w]
  change (if Q q.1 < a then _ else _) - (if Q q.1 < b then _ else _) ≤
    surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q + ⟪H,ζ q.1 • w⟫_ℝ
  rw [hDiv, real_inner_smul_right, hPair]
  by_cases hCut : Q q.1 < b
  · rw [ite_eq_left hCut]
    have hLower := densityProfile_core_lower ha hb (sq_nonneg ‖w‖) hab
    have hs := densityProfile_square_le_neg_deriv ha hb (sq_nonneg ‖w‖)
    have hp := real_inner_le_norm (-H) N
    rw [inner_neg_left, norm_neg] at hp
    have hCurv := curvature_square_lower hs.1 hs.2 (by linarith : -‖H‖ * ‖N‖ ≤ ⟪H,N⟫_ℝ)
    change _ ≤ _ + densityProfile a b (Q q.1) * ⟪H,N⟫_ℝ
    linarith only [hLower, hCurv]
  · have hZero := densityProfile_eq_zero (a := a) hb (le_of_not_gt hCut)
    have hSmall : ¬ Q q.1 < a := by linarith [le_of_not_gt hCut]
    simp [ite_eq_right hCut, ite_eq_right hSmall, hZero.1, hZero.2, ζ]

variable [MeasurableSpace E] [BorelSpace E]

/-- The critical estimate with curvature tested before the position–plane
pushforward. This keeps the curvature attached to its material sheet. -/
private theorem critical_surface_material_ball_mass_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P : X → SurfaceVarifoldPoint E) (hP : Measurable P)
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W] (hPush : μ.map P = W)
    (H : X → E)
    (hNormal : ∀ᵐ x ∂μ, ∀ v : E, ⟪H x,(P x).2.val v⟫_ℝ = 0)
    (hFirst : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      Integrable (fun x ↦ ⟪H x,Y (P x).1⟫_ℝ) μ ∧
      surfaceVarifoldFirstVariation W Y = -∫ x, ⟪H x,Y (P x).1⟫_ℝ ∂μ)
    (y : E) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (hsR : s^2 ≤ R^2/2)
    (hH2 : IntegrableOn (fun x ↦ ‖H x‖^2) ((Prod.fst ∘ P) ⁻¹' Metric.ball y R) μ) :
    μ.real ((Prod.fst ∘ P) ⁻¹' Metric.ball y s) / s^2 ≤
      32 * μ.real ((Prod.fst ∘ P) ⁻¹' Metric.ball y R) / R^2 +
        ∫ x in (Prod.fst ∘ P) ⁻¹' Metric.ball y R, ‖H x‖^2 ∂μ := by
  let Y (x : E) := densityProfile (s^2) (R^2) (‖x-y‖^2) • (x-y)
  have hs₂ := sq_pos_of_pos hs
  have hR₂ := sq_pos_of_pos hR
  have hQ : ContDiff ℝ 1 (fun x : E ↦ ‖x-y‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hζ : ContDiff ℝ 1 (fun x : E ↦ densityProfile (s^2) (R^2) (‖x-y‖^2)) := by
    unfold densityProfile densityBump
    exact (contDiff_posPartSq.comp (contDiff_const.sub (hQ.div_const _))).div
      (hQ.add contDiff_const) (fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg ‖x-y‖) hs₂).ne')
  have hY : ContDiff ℝ 1 Y := hζ.smul (contDiff_id.sub contDiff_const)
  have hYc : HasCompactSupport Y := by
    apply (isCompact_closedBall y R).of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have hh : R ≤ ‖x-y‖ := le_of_lt (lt_of_not_ge fun hh ↦ hn (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hh))
    have hq := (sq_le_sq₀ hR.le (norm_nonneg (x-y))).2 hh
    exact hx (by simp only [Y, (densityProfile_eq_zero hR₂ hq).1, zero_smul])
  let B (r : ℝ) := (Prod.fst ∘ P) ⁻¹' Metric.ball y r
  have hBm (r : ℝ) : MeasurableSet (B r) := measurableSet_ball.preimage (measurable_fst.comp hP)
  have hBfin (r : ℝ) : μ (B r) < ⊤ := by
    have hBall : MeasurableSet ((Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' Metric.ball y r) :=
      measurableSet_ball.preimage measurable_fst
    change μ (P ⁻¹' (Prod.fst ⁻¹' Metric.ball y r)) < ⊤
    rw [← Measure.map_apply hP hBall, hPush]
    exact lt_of_le_of_lt (measure_mono (preimage_mono Metric.ball_subset_closedBall))
      (isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall y r)).measure_lt_top
  let f (_ : X) : ℝ := 1/(8*s^2)
  let g (_ : X) : ℝ := 4/R^2
  let k (x : X) : ℝ := ‖H x‖^2/8
  have hf : Integrable ((B s).indicator f) μ :=
    (integrableOn_const (hBfin s).ne).integrable_indicator (hBm s)
  have hg : Integrable ((B R).indicator g) μ :=
    (integrableOn_const (hBfin R).ne).integrable_indicator (hBm R)
  have hk : Integrable ((B R).indicator k) μ := by
    rw [integrable_indicator_iff (hBm R)]
    exact hH2.div_const _
  obtain ⟨hCurv, hEq⟩ := hFirst Y hY hYc
  have hDc := continuous_surfaceVarifoldDivergence hY
  have hD := hDc.integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hYc) (μ := W)
  have hDP : Integrable (surfaceVarifoldDivergence Y ∘ P) μ :=
    (hPush ▸ hD : Integrable (surfaceVarifoldDivergence Y) (μ.map P)).comp_measurable hP
  have hDir : (∫ x, (surfaceVarifoldDivergence Y ∘ P) x ∂μ) = surfaceVarifoldFirstVariation W Y := by
    simp only [comp_apply]
    rw [← integral_map hP.aemeasurable hDc.aestronglyMeasurable, hPush, surfaceVarifoldFirstVariation]
  have hPoint : ∀ᵐ x ∂μ, (B s).indicator f x - (B R).indicator g x - (B R).indicator k x ≤
      surfaceVarifoldDivergence Y (P x) + ⟪H x,Y (P x).1⟫_ℝ := by
    filter_upwards [hNormal] with x hx
    have hBall (r : ℝ) (hr : 0 < r) : x ∈ B r ↔ ‖(P x).1-y‖^2 < r^2 := by
      simp only [B, mem_preimage, comp_apply, Metric.mem_ball, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) hr.le]
    have hh := densityTest_pointwise (P x) (H x) y hs₂ hR₂ hsR (hx ((P x).1-y))
    dsimp only at hh
    change _ ≤ surfaceVarifoldDivergence Y (P x) + ⟪H x,Y (P x).1⟫_ℝ at hh
    simp only [indicator, hBall s hs, hBall R hR, f, g, k]
    split_ifs at hh ⊢ <;> linarith only [hh]
  have hInt := integral_mono_ae ((hf.sub hg).sub hk) (hDP.add hCurv) hPoint
  rw [integral_sub' (hf.sub hg) hk, integral_sub' hf hg, integral_add' hDP hCurv,
    hDir, hEq, neg_add_cancel,
    integral_indicator (hBm s), integral_indicator (hBm R), integral_indicator (hBm R)] at hInt
  have hkInt : ∫ x in B R, k x ∂μ = (∫ x in B R, ‖H x‖^2 ∂μ) / 8 := integral_div _ _
  rw [hkInt] at hInt
  simp only [f, g, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hInt
  change μ.real (B s) / s^2 ≤ 32 * μ.real (B R) / R^2 + (∫ x in B R, ‖H x‖^2 ∂μ)
  calc
    _ = 8 * (μ.real (B s) * (1/(8*s^2))) := by ring
    _ ≤ 8 * (μ.real (B R) * (4/R^2) + (∫ x in B R, ‖H x‖^2 ∂μ) / 8) := by linarith
    _ = _ := by ring

/-- The critical surface estimate for a varifold with normal lifted mean
curvature and its tested first variation. -/
public theorem critical_surface_ball_mass_le
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (H : SurfaceVarifoldPoint E → E)
    (hNormal : ∀ᵐ q ∂W, ∀ v : E, ⟪H q,q.2.val v⟫_ℝ = 0)
    (hFirst : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      Integrable (fun q ↦ ⟪H q,Y q.1⟫_ℝ) W ∧
      surfaceVarifoldFirstVariation W Y = -∫ q, ⟪H q,Y q.1⟫_ℝ ∂W)
    (y : E) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (hsR : s^2 ≤ R^2/2)
    (hH2 : IntegrableOn (fun q ↦ ‖H q‖^2) (Prod.fst ⁻¹' Metric.ball y R) W) :
    (surfaceVarifoldMass W).real (Metric.ball y s) / s^2 ≤
      32 * (surfaceVarifoldMass W).real (Metric.ball y R) / R^2 +
        ∫ q in Prod.fst ⁻¹' Metric.ball y R, ‖H q‖^2 ∂W := by
  have hMass (r : ℝ) : (surfaceVarifoldMass W).real (Metric.ball y r) =
      W.real (Prod.fst ⁻¹' Metric.ball y r) := by
    simp only [measureReal_def, surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball]
  rw [hMass, hMass]
  exact critical_surface_material_ball_mass_le W id measurable_id W Measure.map_id H
    hNormal hFirst y hs hR hsR hH2

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold planeModel ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- The critical (L^2) estimate for the actual material Gram area and
mean curvature of a proper immersed surface, with every sheet retained. -/
public theorem critical_ball_mass_le (S : ProperImmersedSurfaceSlice M E)
    (y : E) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (hsR : s^2 ≤ R^2/2) :
    S.area.real (S.position ⁻¹' Metric.ball y s) / s^2 ≤
      32 * S.area.real (S.position ⁻¹' Metric.ball y R) / R^2 +
        ∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖^2 ∂S.area := by
  let P (x : M) : SurfaceVarifoldPoint E := (S.position x,S.tangentPlane x)
  let := S.isFiniteMeasureOnCompacts_varifold
  let := S.area_compact_finite
  have hP : Measurable P := (S.proper.continuous.prodMk S.continuous_tangentPlane).measurable
  have hE : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖^2)
      (S.position ⁻¹' Metric.ball y R) S.area := by
    apply IntegrableOn.mono_set _ (preimage_mono Metric.ball_subset_closedBall)
    exact (S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact
      (S.proper.isCompact_preimage (isCompact_closedBall y R))
  refine critical_surface_material_ball_mass_le S.area P hP S.varifold rfl S.meanCurvature
    (Eventually.of_forall S.inner_meanCurvature_tangentProjection_eq_zero) ?_ y hs hR hsR hE
  intro Y hY hYc
  exact (firstVariation_immersedMaterialSurfaceVarifold S.charts S.inverse S.cover S.position
    S.proper S.chartSmooth S.inverseMeasurable S.inverse_eq S.transitions S.smooth
    S.frameIndependent S.area S.area_chart Y hY hYc).2

/-- Passing through the exact material density limit controls the number of
sheets at any point by the mass and squared mean curvature in an ambient ball. -/
public theorem critical_density_le (S : ProperImmersedSurfaceSlice M E)
    (y : E) {R : ℝ} (hR : 0 < R) :
    Real.pi * (Nat.card ↥(S.position ⁻¹' {y}) : ℝ) ≤
      32 * S.area.real (S.position ⁻¹' Metric.ball y R) / R^2 +
        ∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖^2 ∂S.area := by
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hDens := S.tendsto_normalized_varifoldMass_ball y
  have hLim : Tendsto (fun r : ℝ ↦ S.area.real (S.position ⁻¹' Metric.ball y r) / r^2)
      (𝓝[>] 0) (𝓝 (Real.pi * (Nat.card ↥(S.position ⁻¹' {y}) : ℝ))) := by
    apply (tendsto_const_nhds.mul hDens).congr'
    filter_upwards [hPos] with r hr
    rw [S.surfaceVarifoldMass_eq, Measure.map_apply S.proper.continuous.measurable measurableSet_ball]
    change Real.pi * ((S.area (S.position ⁻¹' Metric.ball y r)).toReal / (Real.pi * r^2)) =
      (S.area (S.position ⁻¹' Metric.ball y r)).toReal / r^2
    field_simp [Real.pi_ne_zero, hr.ne']
  apply le_of_tendsto hLim
  have hSmallN : ∀ᶠ r : ℝ in 𝓝 0, r^2 < R^2/2 :=
    (continuousAt_id.pow 2) (Iio_mem_nhds (by simpa using (show 0 < R^2/2 by positivity)))
  filter_upwards [hPos, hSmallN.filter_mono nhdsWithin_le_nhds] with r hr hrsmall
  exact S.critical_ball_mass_le y hr hR hrsmall.le

/-- A ball centered at an immersed point has a positive lower bound on the
sum of its normalized mass and its critical curvature energy. -/
public theorem pi_le_mass_and_energy_of_mem_range (S : ProperImmersedSurfaceSlice M E)
    {y : E} (hy : y ∈ range S.position) {R : ℝ} (hR : 0 < R) :
    Real.pi ≤ 32 * S.area.real (S.position ⁻¹' Metric.ball y R) / R^2 +
      ∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖^2 ∂S.area := by
  obtain ⟨x, hx⟩ := hy
  have hFinite : Finite ↥(S.position ⁻¹' {y}) := (S.finite_position_fiber y).to_subtype
  have hNonempty : Nonempty ↥(S.position ⁻¹' {y}) := ⟨⟨x, hx⟩⟩
  have hCard : (1 : ℝ) ≤ (Nat.card ↥(S.position ⁻¹' {y}) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := ↥(S.position ⁻¹' {y}))
  calc
    Real.pi = Real.pi * 1 := (mul_one _).symm
    _ ≤ Real.pi * (Nat.card ↥(S.position ⁻¹' {y}) : ℝ) :=
      mul_le_mul_of_nonneg_left hCard Real.pi_pos.le
    _ ≤ _ := S.critical_density_le y hR

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
