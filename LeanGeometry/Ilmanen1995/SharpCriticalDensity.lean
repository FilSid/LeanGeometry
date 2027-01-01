module

public import LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import all LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import LeanGeometry.Ilmanen1995.OpenMaterialVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp coefficient in the two-dimensional critical area estimate

Smooth both inverse-distance cutoffs by replacing the squared distance
with a rounded maximum. Splitting the mean curvature pairing according
to the derivative of the inner maximum keeps the coefficient of area
exactly one in the limit, including on individual material components.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

private noncomputable def roundedMax (a b q : ℝ) : ℝ :=
  (a+b)/2 + ((max 0 (q-a))^2 - (max 0 (q-b))^2) / (2*(b-a))

private noncomputable def roundedSlope (a b q : ℝ) : ℝ :=
  (max 0 (q-a) - max 0 (q-b)) / (b-a)

private theorem rounded_deriv {a b q : ℝ} :
    HasDerivAt (roundedMax a b) (roundedSlope a b q) q := by
  have hd (r : ℝ) : HasDerivAt (fun x ↦ (max 0 (x-r))^2) (2 * max 0 (q-r)) q := by
    simpa only [comp_def, id_eq, mul_one] using
      (hasDerivAt_posPartSq (q-r)).comp q ((hasDerivAt_id q).sub_const r)
  apply (((hd a).sub (hd b)).div_const (2*(b-a)) |>.const_add ((a+b)/2)).congr_deriv
  unfold roundedSlope
  rw [div_mul_eq_div_div]
  ring

private theorem rounded_smooth (a b : ℝ) : ContDiff ℝ 1 (roundedMax a b) := by
  have h (r : ℝ) : ContDiff ℝ 1 (fun x ↦ (max 0 (x-r))^2) :=
    contDiff_posPartSq.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.add (((h a).sub (h b)).div_const _)

private theorem rounded_left {a b q : ℝ} (hab : a < b) (hq : q ≤ a) :
    roundedMax a b q = (a+b)/2 ∧ roundedSlope a b q = 0 := by
  simp [roundedMax, roundedSlope, max_eq_left (sub_nonpos.mpr hq),
    max_eq_left (sub_nonpos.mpr (hq.trans hab.le))]

private theorem rounded_right {a b q : ℝ} (hab : a < b) (hq : b ≤ q) :
    roundedMax a b q = q ∧ roundedSlope a b q = 1 := by
  unfold roundedMax roundedSlope
  rw [max_eq_right (sub_nonneg.mpr hq),max_eq_right (sub_nonneg.mpr (hab.le.trans hq))]
  have h := sub_pos.mpr hab
  constructor <;> field_simp <;> ring

private theorem rounded_bounds {a b q : ℝ} (hab : a < b) :
    a ≤ roundedMax a b q ∧ q ≤ roundedMax a b q ∧ roundedMax a b q ≤ max b q ∧
      0 ≤ roundedSlope a b q ∧ roundedSlope a b q ≤ 1 := by
  rcases le_total q a with h|h
  · rw [(rounded_left hab h).1, (rounded_left hab h).2, max_eq_left (h.trans hab.le)]
    constructor
    · linarith
    exact ⟨by linarith, by linarith, le_rfl, zero_le_one⟩
  rcases le_total b q with k|k
  · rw [(rounded_right hab k).1, (rounded_right hab k).2,max_eq_right k]
    exact ⟨hab.le.trans k,le_rfl,le_rfl,zero_le_one,le_rfl⟩
  have hp := sub_pos.mpr hab
  unfold roundedMax roundedSlope
  rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr k),max_eq_left k]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine ⟨?_,?_,?_,div_nonneg (sub_nonneg.mpr h) hp.le,(div_le_one hp).mpr (by linarith)⟩
  · linarith [div_nonneg (sq_nonneg (q-a)) (show 0 ≤ 2*(b-a) by positivity)]
  · field_simp
    nlinarith [sq_nonneg (q-b)]
  · field_simp
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) (show q-a ≤ b-a by linarith) 2]

private noncomputable def invAnnulus (a b c d q : ℝ) : ℝ :=
  1 / roundedMax a b q - 1 / roundedMax c d q

private noncomputable def invAnnulusDeriv (a b c d q : ℝ) : ℝ :=
  -roundedSlope a b q / roundedMax a b q ^ 2 + roundedSlope c d q / roundedMax c d q ^ 2

private theorem annulus_deriv {a b c d q : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    HasDerivAt (invAnnulus a b c d) (invAnnulusDeriv a b c d q) q := by
  have h₁ := ha.trans_le (rounded_bounds (q := q) hab).1
  have h₂ := (((ha.trans hab).trans_le hbc).trans_le (rounded_bounds (q := q) hcd).1)
  apply (((hasDerivAt_const q (1:ℝ)).div rounded_deriv h₁.ne').sub
    ((hasDerivAt_const q (1:ℝ)).div rounded_deriv h₂.ne')).congr_deriv
  unfold invAnnulusDeriv
  ring

private theorem annulus_cut {a b c d q : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (h : d ≤ q) :
    invAnnulus a b c d q = 0 ∧ invAnnulusDeriv a b c d q = 0 := by
  obtain ⟨h₁,h₂⟩ := rounded_right hab (hbc.trans (hcd.le.trans h))
  obtain ⟨h₃,h₄⟩ := rounded_right hcd h
  simp [invAnnulus,invAnnulusDeriv,h₁,h₂,h₃,h₄,neg_div]


private theorem annulus_bounds {a b c d q : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (hq : 0 ≤ q) :
    let γ := invAnnulus a b c d q
    let γ' := invAnnulusDeriv a b c d q
    let t := roundedSlope a b q
    0 ≤ γ ∧ γ ≤ 1 / roundedMax a b q ∧ t * γ^2 ≤ -γ' ∧
      (1-t)/roundedMax a b q - 1/c ≤ γ + q*γ' := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := rounded_bounds (q := q) hab
  obtain ⟨k₁,k₂,_,k₄,k₅⟩ := rounded_bounds (q := q) hcd
  have hc := (ha.trans hab).trans_le hbc
  have hr := ha.trans_le h₁
  have hu := hc.trans_le k₁
  have hrs : roundedMax a b q ≤ roundedMax c d q := h₃.trans (max_le (hbc.trans k₁) k₂)
  have hz := one_div_le_one_div_of_le hr hrs
  have hz' := one_div_le_one_div_of_le hc k₁
  have hcmp : roundedSlope c d q ≤ roundedSlope a b q := by
    rcases le_total q c with h|h
    · rwa [(rounded_left hcd h).2]
    · rwa [(rounded_right hab (hbc.trans h)).2]
  dsimp only [invAnnulus, invAnnulusDeriv]
  refine ⟨sub_nonneg.mpr hz, sub_le_self _ (by positivity),?_,?_⟩
  · have hp := mul_le_mul_of_nonneg_right hcmp (sq_nonneg (1/roundedMax c d q))
    have ho := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hz (show 0 ≤ 1 / roundedMax c d q by positivity)) h₄
    simp only [div_pow,one_pow] at hp
    rw [neg_div]
    simp only [div_eq_mul_inv, ← inv_pow] at hp ho ⊢
    linarith only [hp,ho]
  · have hp : q * (roundedSlope a b q / roundedMax a b q ^ 2) ≤
        roundedSlope a b q / roundedMax a b q := by
      field_simp
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right h₂ h₄
    have ho : 0 ≤ q * (roundedSlope c d q / roundedMax c d q ^ 2) := by positivity
    rw [neg_div]
    simp only [div_eq_mul_inv] at hp ho hz' ⊢
    linarith only [hp,ho,hz']

private theorem annulus_pairing {γ γ' t H n z : ℝ}
    (hγ : 0 ≤ γ) (hγ' : t * γ^2 ≤ -γ') (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : -H*n ≤ z) :
    -H^2/8 + (1-t)*γ*z ≤ -2*γ'*n^2 + γ*z := by
  have h₁ := mul_le_mul_of_nonneg_left hp (mul_nonneg ht hγ)
  have h₂ := mul_le_mul_of_nonneg_right hγ' (sq_nonneg n)
  have h₃ := mul_nonneg ht (sq_nonneg (H - 4*γ*n))
  have h₄ := mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg H)
  linarith only [h₁,h₂,h₃,h₄]

private theorem annulus_pointwise {a b c d q η H n z : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (hq : 0 ≤ q) (hη : 0 < η) (hη' : η < 1)
    (hp : -H*n ≤ z) (hsmall : q < b → -η ≤ z) :
    let γ := invAnnulus a b c d q
    let γ' := invAnnulusDeriv a b c d q
    (if q < a then (2-η)/b else 0) - (if q < d then 2/c + H^2/8 else 0) ≤
      2 * (γ + q*γ') - 2*γ'*n^2 + γ*z := by
  dsimp only
  by_cases h : q < d
  · rw [ite_eq_left h]
    obtain ⟨h₁,_,h₃,ht,ht'⟩ := rounded_bounds (q := q) hab
    obtain ⟨hγ,hγ₁,hγ',hl⟩ := annulus_bounds ha hab hbc hcd hq
    have hp' := annulus_pairing hγ hγ' ht ht' hp
    have hcore : (if q < a then (2-η)/b else 0) ≤
        2*((1-roundedSlope a b q)/roundedMax a b q) +
          (1-roundedSlope a b q)*invAnnulus a b c d q*z := by
      rcases lt_or_ge q b with hq'|hq'
      · have hh := mul_le_mul_of_nonneg_left (hsmall hq') hγ
        have hh' := mul_le_mul_of_nonneg_right hγ₁ hη.le
        have hs := ha.trans_le h₁
        have hv : 0 ≤ 2-η := by linarith
        rw [max_eq_left hq'.le] at h₃
        split_ifs with he
        · rw [(rounded_left hab he.le).2]
          have hl' := div_le_div_of_nonneg_left hv hs h₃
          simp only [div_eq_mul_inv] at hl' hh' ⊢
          linarith only [hh,hh',hl']
        · have hu := div_nonneg hv hs.le
          have hz : 0 ≤ 2*(1/roundedMax a b q) + invAnnulus a b c d q*z := by
            simp only [div_eq_mul_inv] at hu hh' ⊢
            linarith only [hu,hh,hh']
          simp only [div_eq_mul_inv] at hz ⊢
          linarith only [mul_nonneg (sub_nonneg.mpr ht') hz]
      · simp [(rounded_right hab hq').2, not_lt_of_ge (hab.le.trans hq')]
    rw [show 2/c = 2*(1/c) by ring]
    linarith only [hl,hp',hcore]
  · obtain ⟨h₁,h₂⟩ := annulus_cut hab hbc hcd (le_of_not_gt h)
    have hh := not_lt_of_ge ((hab.le.trans hbc).trans (hcd.le.trans (le_of_not_gt h)))
    simp [h,hh,h₁,h₂]


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem radial_bound (q : SurfaceVarifoldPoint E) (H y : E)
    {a b c d η : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hη : 0 < η) (hη' : η < 1)
    (hNormal : ⟪H, q.2.val (q.1-y)⟫_ℝ = 0)
    (hsmall : ‖q.1-y‖^2 < b → -η ≤ ⟪H,q.1-y⟫_ℝ) :
    let Q (x : E) := ‖x-y‖^2
    let Y (x : E) := invAnnulus a b c d (Q x) • (x-y)
    (if Q q.1 < a then (2-η)/b else 0) -
      (if Q q.1 < d then 2/c + ‖H‖^2/8 else 0) ≤
      surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ := by
  dsimp only
  let Q (x : E) := ‖x-y‖^2
  let ζ (x : E) := invAnnulus a b c d (Q x)
  let w := q.1-y
  let N := w - q.2.val w
  have hQ (x : E) : HasFDerivAt Q ((2 : ℝ) • innerSL ℝ (x-y)) x := by
    convert ((hasFDerivAt_id x).sub_const y).norm_sq using 1 <;> simp [Q, id_eq, two_smul]
  have hζ (x : E) : HasFDerivAt ζ (invAnnulusDeriv a b c d (Q x) •
      ((2 : ℝ) • innerSL ℝ (x-y))) x :=
    (annulus_deriv ha hab hbc hcd).comp_hasFDerivAt x (hQ x)
  have hInner : ⟪w, q.2.val w⟫_ℝ = Q q.1 - ‖N‖^2 := by
    obtain ⟨L, _, hL⟩ := q.2.property
    have hOrth := L.starProjection_inner_eq_zero w (L.starProjection w) (L.starProjection_apply_mem w)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hOrth
    dsimp only [Q, N, w]
    rw [← hL,sub_eq_zero.mp hOrth,eq_sub_iff_add_eq]
    simpa only [L.starProjection_orthogonal_val] using
      (Submodule.norm_sq_eq_add_norm_sq_starProjection (q.1-y) L).symm
  have hPair : ⟪H,w⟫_ℝ = ⟪H,N⟫_ℝ := by
    simp only [N, inner_sub_right, hNormal, sub_zero, w]
  have hp := real_inner_le_norm (-H) N
  rw [inner_neg_left, norm_neg, ← hPair] at hp
  have hBound := annulus_pointwise ha hab hbc hcd (sq_nonneg ‖w‖) hη hη'
    (by linarith only [hp] : -‖H‖ * ‖N‖ ≤ ⟪H,w⟫_ℝ) hsmall
  refine hBound.trans_eq ?_
  change _ = surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q + ⟪H,ζ q.1 • w⟫_ℝ
  rw [surfaceVarifoldDivergence_smul_centered (fun x ↦ (hζ x).differentiableAt) y q,
    (hζ q.1).fderiv, real_inner_smul_right]
  change _ = 2 * ζ q.1 + (_ • ((2 : ℝ) • innerSL ℝ w)) (q.2.val w) + _
  simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, hInner, ζ, Q, w]
  ring

variable [MeasurableSpace E] [BorelSpace E]

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 900000 in
/-- A two-radius estimate on an individual clopen part. The hypothesis on the
pairing is only needed in the shrinking inner ball. -/
public theorem mass_le_clopen_of_small_pairing
    (S : ProperImmersedSurfaceSlice M E) (A : Set M) (hA : IsClopen A) (y : E)
    {s b c r η : ℝ} (hs : 0 < s) (hr : 0 < r) (hab : s^2 < b) (hbc : b ≤ c)
    (hcd : c < r^2) (hη : 0 < η) (hη' : η < 1)
    (hsmall : ∀ z, ‖S.position z - y‖^2 < b → -η ≤ ⟪S.meanCurvature z,S.position z - y⟫_ℝ) :
    S.area.real (A ∩ S.position ⁻¹' Metric.ball y s) * ((2-η)/b) ≤
      S.area.real (A ∩ S.position ⁻¹' Metric.ball y r) * (2/c) +
        (∫ z in A ∩ S.position ⁻¹' Metric.ball y r, ‖S.meanCurvature z‖^2 ∂S.area) / 8 := by
  let Y (x : E) := invAnnulus (s^2) b c (r^2) (‖x-y‖^2) • (x-y)
  have hs₂ := sq_pos_of_pos hs
  have hc := (hs₂.trans hab).trans_le hbc
  have hQ : ContDiff ℝ 1 (fun x : E ↦ ‖x-y‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hζ : ContDiff ℝ 1 (invAnnulus (s^2) b c (r^2)) :=
    (contDiff_const.div (rounded_smooth _ _)
      (fun _ ↦ (hs₂.trans_le (rounded_bounds hab).1).ne')).sub
        (contDiff_const.div (rounded_smooth _ _)
          (fun _ ↦ (hc.trans_le (rounded_bounds hcd).1).ne'))
  have hY : ContDiff ℝ 1 Y := (hζ.comp hQ).smul (contDiff_id.sub contDiff_const)
  have hYc : HasCompactSupport Y := by
    apply (isCompact_closedBall y r).of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have hh : r ≤ ‖x-y‖ := le_of_lt (lt_of_not_ge fun hh ↦ hn (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hh))
    have hq := (sq_le_sq₀ hr.le (norm_nonneg (x-y))).2 hh
    exact hx (by simp only [Y, (annulus_cut hab hbc hcd hq).1, zero_smul])
  let := S.area_compact_finite
  have hYk := S.proper.isCompact_preimage hYc
  have hEq := firstVariation_on_open (S := S) hA.isOpen hY (hYk.inter_left hA.isClosed)
  have hD : IntegrableOn (fun z ↦ surfaceVarifoldDivergence Y (S.position z,S.tangentPlane z))
      A S.area := by
    refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport
      ((continuous_surfaceVarifoldDivergence hY).comp
        (S.proper.continuous.prodMk S.continuous_tangentPlane)) ?_)
    apply hYk.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hYk.isClosed
    intro z hz
    by_contra hn
    exact hz (surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hn)
  have hP : IntegrableOn (fun z ↦ ⟪S.meanCurvature z,Y (S.position z)⟫_ℝ) A S.area := by
    refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport
      (S.continuous_meanCurvature.inner (hY.continuous.comp S.proper.continuous)) ?_)
    apply hYk.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hYk.isClosed
    intro z hz
    by_contra hn
    apply hz
    change ⟪S.meanCurvature z,Y (S.position z)⟫_ℝ = 0
    rw [image_eq_zero_of_notMem_tsupport hn,inner_zero_right]
  let B (t : ℝ) := S.position ⁻¹' Metric.ball y t
  have hBm (t : ℝ) : MeasurableSet (B t) := measurableSet_ball.preimage S.proper.continuous.measurable
  have hBfin (t : ℝ) : S.area.restrict A (B t) < ⊤ := by
    refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
    exact lt_of_le_of_lt (measure_mono (preimage_mono Metric.ball_subset_closedBall))
      (S.proper.isCompact_preimage (isCompact_closedBall y t)).measure_lt_top
  let f (_ : M) : ℝ := (2-η)/b
  let g (_ : M) : ℝ := 2/c
  let k (z : M) := ‖S.meanCurvature z‖^2/8
  have hf : Integrable ((B s).indicator f) (S.area.restrict A) :=
    (integrableOn_const (hBfin s).ne).integrable_indicator (hBm s)
  have hg : Integrable ((B r).indicator g) (S.area.restrict A) :=
    (integrableOn_const (hBfin r).ne).integrable_indicator (hBm r)
  have hk : Integrable ((B r).indicator k) (S.area.restrict A) := by
    rw [integrable_indicator_iff (hBm r)]
    exact ((S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact
      (μ := S.area.restrict A) (S.proper.isCompact_preimage (isCompact_closedBall y r))
      |>.mono_set (preimage_mono Metric.ball_subset_closedBall)).div_const _
  have hPoint (z : M) : (B s).indicator f z - (B r).indicator g z - (B r).indicator k z ≤
      surfaceVarifoldDivergence Y (S.position z,S.tangentPlane z) +
        ⟪S.meanCurvature z,Y (S.position z)⟫_ℝ := by
    have hBall (t : ℝ) (ht : 0 < t) : z ∈ B t ↔ ‖S.position z-y‖^2 < t^2 := by
      simp only [B, mem_preimage, Metric.mem_ball, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) ht.le]
    have hh := radial_bound (S.position z,S.tangentPlane z) (S.meanCurvature z) y hs₂ hab hbc hcd
      hη hη' (S.inner_meanCurvature_tangentProjection_eq_zero z _) (hsmall z)
    refine le_trans ?_ hh
    simp only [indicator, hBall s hs, hBall r hr, f, g, k]
    split_ifs <;> linarith
  have hInt := integral_mono ((hf.sub hg).sub hk) (hD.integrable.add hP.integrable) hPoint
  rw [integral_sub' (hf.sub hg) hk, integral_sub' hf hg, integral_add' hD.integrable hP.integrable,
    hEq, neg_add_cancel, integral_indicator (hBm s), integral_indicator (hBm r),
    integral_indicator (hBm r), Measure.restrict_restrict (hBm s),
    Measure.restrict_restrict (hBm r)] at hInt
  simp only [f,g,k,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,
    integral_div,inter_comm _ A] at hInt
  dsimp only [B] at hInt
  linarith only [hInt]

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
