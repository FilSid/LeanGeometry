module

public import LeanGeometry.Ilmanen1995.LocalMovingPlaneLimits
public import LeanGeometry.Ilmanen1995.OrthogonalSurfaceGraph
public import LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import all LeanGeometry.Ilmanen1995.AffineHeightTest
import all LeanGeometry.Ilmanen1995.AffineHeightMonotonicity
import all LeanGeometry.Ilmanen1995.HeightRadialDerivative
import all LeanGeometry.Ilmanen1995.HeightCutoffMass
import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import all LeanGeometry.Ilmanen1995.HeightAverageTaylor
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.ScalarHeightImprovement
import all LeanGeometry.Ilmanen1995.ScalarHeightIteration
import all LeanGeometry.Ilmanen1995.LocalNormalControl
import all LeanGeometry.Ilmanen1995.TangentPlaneLift
import all LeanGeometry.Ilmanen1995.OpenSurfaceProjection
import all LeanGeometry.Ilmanen1995.GraphTaylorRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local `C¹,¹ᐟ²` orthogonal graphs for weak static shrinkers on open sets -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}

private theorem variation_bound_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (v : E) {y : E} {r A : ℝ} (hr : 0 < r) (hSub : Metric.closedBall y r ⊆ U₀)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → u x ∈ Icc 0 A) :
    surfaceVarifoldFirstVariation W (test u v y r) ≤
      ((‖y‖ + r) / 2) * (r * (A + r * ‖v‖)) * (surfaceVarifoldMass W).real (Metric.ball y r) := by
  let := h.1
  let Y := test u v y r
  let U : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.ball y r
  have hm : MeasurableSet U := measurable_fst Metric.isOpen_ball.measurableSet
  have hi : Integrable (surfaceVarifoldDriftTest Y) W :=
    (continuous_surfaceVarifoldDriftTest (test_smooth hu v y r).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_surfaceVarifoldDriftTest (test_compact u v y hr))
  have he : W.real U = (surfaceVarifoldMass W).real (Metric.ball y r) := by
    rw [measureReal_def, measureReal_def, surfaceVarifoldMass,
      Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hf : W U ≠ ⊤ := by
    simpa [U, surfaceVarifoldMass, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
      using (measure_ball_lt_top (μ := surfaceVarifoldMass W) (x := y) (r := r)).ne
  have ho (q : SurfaceVarifoldPoint E) (hq : q ∉ U) : surfaceVarifoldDriftTest Y q = 0 := by
    simp only [surfaceVarifoldDriftTest, Y, test_zero u v hr hq, inner_zero_right]
  have hs : ∀ᵐ q ∂W, q.1 ∈ (surfaceVarifoldMass W).support :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := surfaceVarifoldMass W))
  let C := (‖y‖ + r) * (r * (A + r * ‖v‖))
  have hb : (∫ q in U, surfaceVarifoldDriftTest Y q ∂W) ≤ ∫ _ in U, C ∂W := by
    apply integral_mono_ae hi.integrableOn (integrableOn_const hf)
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hs] with q hq hq'
    have hz : ‖q.1 - y‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hq
    have hz' : ‖q.1‖ ≤ ‖y‖ + r := by linarith [norm_sub_norm_le q.1 y]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul ((norm_surfaceVarifoldNormalPosition_le q).trans hz')
        (test_bound v hq (ha _ hq' hq)) (norm_nonneg _) (by positivity))
  have hYsupp : tsupport Y ⊆ U₀ := by
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans hSub
    exact Metric.ball_subset_closedBall (by_contra fun hh ↦ hx (test_zero u v hr hh))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ho] at hb
  rw [setIntegral_const, smul_eq_mul, he] at hb
  rw [h.2 _ (test_smooth hu v y r) (test_compact u v y hr) hYsupp]
  unfold C Y at hb
  linarith

private theorem radial_derivative_bound_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {y : E} {R A D r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hSub : Metric.closedBall y R ⊆ U₀)
    (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A)
    (hd : (surfaceVarifoldMass W).real (Metric.ball y r) ≤ D * r ^ 2) :
    2 * radial W u A y r - r * deriv (radial W u A y) r ≤
      (‖y‖ + R) / 2 * (A + R * ‖v‖) * D * r ^ 3 := by
  let := h.1
  have ha' := fun x hx h ↦ ha x hx (Metric.ball_subset_ball hrR h)
  have hR := hr.trans_le hrR
  refine (test_integral_le_variation hu hdu hr ha').trans
    ((variation_bound_on h hu v hr ((Metric.closedBall_subset_closedBall hrR).trans hSub) ha').trans ?_)
  have h1 : (‖y‖ + r) / 2 ≤ (‖y‖ + R) / 2 := by gcongr
  have h2 : r * (A + r * ‖v‖) ≤ r * (A + R * ‖v‖) := by gcongr
  exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hd
    measureReal_nonneg (by positivity)).trans_eq (by ring)

private theorem radial_monotone_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {y : E} {R A D : ℝ} (hSub : Metric.closedBall y R ⊆ U₀) (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A)
    (hd : ∀ r ∈ Ioc (0 : ℝ) R, (surfaceVarifoldMass W).real (Metric.ball y r) ≤ D * r ^ 2) :
    MonotoneOn (fun r ↦ radial W u A y r / r ^ 2 +
      (‖y‖ + R) / 2 * (A + R * ‖v‖) * D * r) (Ioc 0 R) := by
  let := h.1
  let M := radial W u A y
  let C := (‖y‖ + R) / 2 * (A + R * ‖v‖) * D
  let F := fun r ↦ M r / r ^ 2 + C * r
  have hf (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) R) :
      HasDerivAt F ((r * deriv M r - 2 * M r + C * r ^ 3) / r ^ 3) r := by
    have hm : HasDerivAt M (deriv M r) r :=
      (radial_hasDerivAt hu.continuous hr.1 (fun z hz hz' ↦
        ha z hz (Metric.ball_subset_ball hr.2 hz'))).differentiableAt.hasDerivAt
    refine ((hm.div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.1.ne')).add
      ((hasDerivAt_id r).const_mul C)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hr.1.ne']
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt
  · exact fun r hr ↦ (hf r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioc (0 : ℝ) R := interior_subset hr
    rw [(hf r hr').deriv]
    apply div_nonneg _ (pow_nonneg hr'.1.le _)
    have hh : 2 * M r - r * deriv M r ≤ C * r ^ 3 :=
      radial_derivative_bound_on h hu hdu hr'.1 hr'.2 hSub hA ha (hd r hr')
    linarith

end SurfaceHeight

open SurfaceHeight in
/-- Local small-scale affine mean-value inequality when the closed test ball
`B̅_R(y)` lies inside `U₀`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.affine_mean_value
    {W : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {y : E} {R A D : ℝ} (hSub : Metric.closedBall y R ⊆ U₀) (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A)
    (hd : ∀ r ∈ Ioc (0 : ℝ) R, (surfaceVarifoldMass W).real (Metric.ball y r) ≤ D * r ^ 2)
    (hR : 0 < R) {d : ℝ}
    (hden : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / s ^ 2)
      (𝓝[>] 0) (𝓝 d)) :
    d / 3 * u y ≤ (∫ x, surfaceHeightCutoff y R x * u x ∂surfaceVarifoldMass W) / R ^ 2 +
      (‖y‖ + R) / 2 * (A + R * ‖v‖) * D * R := by
  let := h.1
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have ht := tendsto_height hden hu.continuous
  have hz : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ht.add (hz.const_mul ((‖y‖ + R) / 2 * (A + R * ‖v‖) * D))
  rw [mul_zero, add_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hh := radial_monotone_on h hu hdu hSub hA ha hd ⟨hr.1, hr.2.le⟩ ⟨hR, le_rfl⟩ hr.2.le
  simp only [radial_eq hu.continuous hR ha, radial_eq hu.continuous hr.1
    (fun z hz hz' ↦ ha z hz (Metric.ball_subset_ball hr.2.le hz'))] at hh
  exact hh

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
variable {c δ H R r : ℝ} {y x : E}

private theorem Disk.lower_average_on (b : Disk W c δ H y R)
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hSub : Metric.closedBall y R ⊆ U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A) :
    u y ≤ average (surfaceVarifoldMass W) c y R u + 2 * H * (A + R * ‖v‖) * R := by
  obtain ⟨d, hd, hd'⟩ := b.lower
  have hy := (ha y b.mem (Metric.mem_ball_self b.radius)).1
  have hc := b.coeff
  have hR := b.radius
  have hH := (add_nonneg (norm_nonneg _) hR.le).trans b.drift
  have hm := h.affine_mean_value hu hdu hSub hA ha b.upper hR hd'
  have hh := (mul_le_mul_of_nonneg_right (by linarith : c ≤ d / 3) hy).trans hm
  have hb : (‖y‖ + R) / 2 * (A + R * ‖v‖) * ((3 + δ) * c) * R ≤
      c * (2 * H * (A + R * ‖v‖) * R) := by
    have h0 := b.slack.1
    calc
      _ ≤ H / 2 * (A + R * ‖v‖) * ((3 + 1) * c) * R := by
        have h1 := b.drift
        have h2 := b.slack.2
        gcongr
      _ = _ := by ring
  unfold average
  rw [← sub_le_iff_le_add, le_div_iff₀' hc]
  linarith only [hb, hh]

private theorem Disk.sub_average_le_on (b : Disk W c δ H y R)
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hSub : Metric.closedBall y R ⊆ U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → |u x| ≤ B) :
    u y - average (surfaceVarifoldMass W) c y R u ≤ δ * B + 2 * H * (2 * B + R * ‖v‖) * R := by
  let := h.1
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let f := surfaceHeightCutoff y R
  let g (z : E) := B + u z
  have hg : ContDiff ℝ 1 g := contDiff_const.add hu
  have hd (z w : E) : fderiv ℝ g z w = ⟪v, w⟫_ℝ := by
    unfold g
    rw [fderiv_const_add, hdu]
  have hbound (z : E) (hz : z ∈ μ.support) (hz' : z ∈ Metric.ball y R) : g z ∈ Icc 0 (2 * B) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (ha z hz hz')
    unfold g
    constructor <;> linarith
  have hh := b.lower_average_on h hSub hg hd (by positivity : 0 ≤ 2 * B) hbound
  have hi := cutoff_integ μ y b.radius
  have hj := cutoff_integ_mul μ hu.continuous y b.radius
  have he : average μ c y R g = (∫ z, f z ∂μ) / R ^ 2 / c * B + average μ c y R u := by
    unfold average g f
    simp_rw [mul_add]
    rw [integral_add (hi.mul_const _) hj, integral_mul_const]
    ring
  have hh' : (∫ z, f z ∂μ) / R ^ 2 / c ≤ 1 + δ := by
    rw [div_le_iff₀ b.coeff, div_le_iff₀ (sq_pos_of_pos b.radius)]
    apply (cutoff_mass_le b.radius b.upper).trans
    linarith only [mul_nonneg (mul_nonneg b.slack.1 b.coeff.le) (sq_nonneg R)]
  change B + u y ≤ average μ c y R g + _ at hh
  rw [he] at hh
  change u y - average μ c y R u ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_right hh' hB]

private theorem Disk.abs_sub_average_le_on (b : Disk W c δ H y R)
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hSub : Metric.closedBall y R ⊆ U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → |u x| ≤ B) :
    |u y - average (surfaceVarifoldMass W) c y R u| ≤ δ * B + 2 * H * (2 * B + R * ‖v‖) * R := by
  apply abs_sub_le_iff.mpr
  refine ⟨b.sub_average_le_on h hSub hu hdu hB ha, ?_⟩
  have hd (z w : E) : fderiv ℝ (fun x ↦ -u x) z w = ⟪-v, w⟫_ℝ := by
    rw [fderiv_fun_neg, neg_apply, hdu, inner_neg_left]
  have hh := b.sub_average_le_on h hSub hu.neg hd hB (fun x hx hy ↦ by simpa using ha x hx hy)
  simp only [average, mul_neg, integral_neg, neg_div, norm_neg] at hh
  unfold average
  linarith only [hh]

private theorem Disk.affine_remainder_on (b : Disk W c δ H y r)
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hSub : Metric.closedBall y r ⊆ U₀)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v, w⟫_ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → |u x| ≤ B)
    {z : E} (bz : Disk W c δ H z (r / 2)) (hz : ‖z - y‖ ≤ r / 2) :
    |u z - u y - ⟪tilt (surfaceVarifoldMass W) c y (r / 2) u, z - y⟫_ℝ| ≤
      2 * δ * B + 4 * H * (2 * B + (r / 2) * ‖v‖) * (r / 2) + 432 * B * (‖z - y‖ / (r / 2)) ^ 2 := by
  let := h.1
  have hr := b.radius
  have hSub_y : Metric.closedBall y (r / 2) ⊆ U₀ :=
    (Metric.closedBall_subset_closedBall (half_le_self hr.le)).trans hSub
  have hSub_z : Metric.closedBall z (r / 2) ⊆ U₀ := by
    refine (fun w hw ↦ hSub ?_)
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub w z y]
  have h1 := (b.subdisk (half_pos hr) (half_le_self hr.le)).abs_sub_average_le_on h hSub_y hu hdu hB
    (fun x hx hx' ↦ ha _ hx (Metric.ball_subset_ball (half_le_self hr.le) hx'))
  have h2 := bz.abs_sub_average_le_on h hSub_z hu hdu hB (fun x hx hx' ↦ ha _ hx (by
    rw [Metric.mem_ball, dist_eq_norm] at hx' ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y]))
  have b' : Disk W c δ H y (2 * (r / 2)) := by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have ht := b'.average_remainder hu.continuous hB
    (fun _ hx hx' ↦ ha _ hx (by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hx')) hz
  rcases abs_le.mp h1 with ⟨h1l, h1u⟩
  rcases abs_le.mp h2 with ⟨h2l, h2u⟩
  rcases abs_le.mp ht with ⟨htl, htu⟩
  apply abs_le.mpr
  constructor <;> linarith only [h1l, h1u, h2l, h2u, htl, htu]

private theorem improve_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀)
    (h0 : Disk W c δ H y r) (hSub : Metric.closedBall y r ⊆ U₀)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 8192)
    (hδ : δ ≤ s ^ 3 / 32) (hb : 0 < b) (hb' : b ≤ 1) (hdr : H * r ≤ s ^ 3 * b / 32)
    {v : E} (hv : ‖v‖ ≤ 2)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v, x - y⟫_ℝ| ≤ b * r) :
    ∃ w : E, ‖v - w‖ ≤ 32 * b ∧ ∀ x ∈ (surfaceVarifoldMass W).support,
      x ∈ Metric.ball y (s ^ 2 * r) → |⟪w, x - y⟫_ℝ| ≤ (s * b) * (s ^ 2 * r) := by
  let := h.1
  let u (x : E) := ⟪v, x - y⟫_ℝ
  have hu : ContDiff ℝ 1 u := (innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)
  have hdu (z w : E) : fderiv ℝ u z w = ⟪v, w⟫_ℝ := by
    have hh := (innerSL ℝ v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    rw [show fderiv ℝ u z = _ from hh.fderiv]
    rfl
  have hr := h0.radius
  have hH := (add_nonneg (norm_nonneg _) hr.le).trans h0.drift
  let a := tilt (surfaceVarifoldMass W) c y (r / 2) u
  refine ⟨v - a, ?_, ?_⟩
  · rw [sub_sub_cancel]
    have h' := h0.subdisk (half_pos hr) (half_le_self hr.le)
    apply (h'.norm_tilt_le (u := u) (mul_nonneg hb.le hr.le) (fun x hx hx' ↦
      ha x hx (Metric.ball_subset_ball (half_le_self hr.le) hx'))).trans
    exact le_of_eq (by field_simp; ring)
  intro z hz hz'
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  have hz2 : ‖z - y‖ ≤ r / 2 :=
    hz'.le.trans ((mul_le_mul_of_nonneg_right (small_scale hs hs') hr.le).trans_eq (by ring))
  have hzr := hw z hz (by rw [Metric.mem_ball, dist_eq_norm]; exact hz2.trans_lt (half_lt_self hr))
  have lt := h0.affine_remainder_on h hSub hu hdu (mul_nonneg hb.le hr.le) ha
    (hzr.subdisk (half_pos hr) (half_le_self hr.le)) hz2
  rw [inner_sub_left]
  simpa only [u, sub_self, inner_zero_right, sub_zero] using
    lt.trans (contraction hs hs' hδ hb hb' hdr hz'.le hv hr hH)

private theorem iterate_improvement_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀)
    (h0 : Disk W c δ H y r) (hSub : Metric.closedBall y r ⊆ U₀)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 8192)
    (hδ : δ ≤ s ^ 3 / 32) (hb : 0 < b) (hb' : b ≤ 1 / 64) (hdr : H * r ≤ s ^ 3 * b / 32)
    {v : E} (hv : ‖v‖ ≤ 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v, x - y⟫_ℝ| ≤ b * r) :
    ∃ f : ℕ → E, f 0 = v ∧ (∀ n, dist (f n) (f (n + 1)) ≤ 32 * b * s ^ n) ∧
    ∀ n, ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y ((s ^ n) ^ 2 * r) →
      |⟪f n, x - y⟫_ℝ| ≤ (s ^ n * b) * ((s ^ n) ^ 2 * r) := by
  let good (n : ℕ) (w : E) := ‖w‖ ≤ 2 - 64 * (s ^ n * b) ∧
    ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y ((s ^ n) ^ 2 * r) →
      |⟪w, x - y⟫_ℝ| ≤ (s ^ n * b) * ((s ^ n) ^ 2 * r)
  have init : good 0 v := by
    simp only [good, pow_zero, one_pow, one_mul]
    exact ⟨by linarith, ha⟩
  have step (n : ℕ) (w : E) (hg : good n w) :
      ∃ w' : E, dist w w' ≤ 32 * b * s ^ n ∧ good (n + 1) w' := by
    have hr := h0.radius
    have hsn := pow_le_one₀ hs.le (by linarith : s ≤ 1) (n := n)
    have hp : 0 < (s ^ n) ^ 2 * r := by positivity
    have hl : (s ^ n) ^ 2 ≤ s ^ n := sq_le (by positivity) hsn
    have hle : (s ^ n) ^ 2 * r ≤ r := mul_le_of_le_one_left hr.le (hl.trans hsn)
    have hH := (add_nonneg (norm_nonneg _) hr.le).trans h0.drift
    have hab : H * ((s ^ n) ^ 2 * r) ≤ s ^ 3 * (s ^ n * b) / 32 := by
      calc
        _ = (s ^ n) ^ 2 * (H * r) := by ring
        _ ≤ s ^ n * (s ^ 3 * b / 32) := by gcongr
        _ = _ := by ring
    obtain ⟨a, hd, hg'⟩ := improve_on h (h0.subdisk hp hle)
      ((Metric.closedBall_subset_closedBall hle).trans hSub)
      (fun z hz hz' ↦ (hw z hz (Metric.ball_subset_ball hle hz')).subdisk hp hle)
      hs hs' hδ (mul_pos (pow_pos hs _) hb)
      ((mul_le_of_le_one_left hb.le hsn).trans (by linarith)) hab
      (hg.1.trans (sub_le_self _ (by positivity))) hg.2
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [dist_eq_norm]
      exact hd.trans_eq (by ring)
    · have hns := mul_le_mul_of_nonneg_right (by linarith : s ≤ 1 / 2)
        (mul_nonneg (pow_nonneg hs.le n) hb.le)
      rw [pow_succ]
      linarith only [norm_sub_norm_le a w, norm_sub_rev a w, hd, hg.1, hns]
    · rw [pow_succ' s n, mul_pow s (s ^ n), mul_assoc s _ b, mul_assoc (s ^ 2) _ r]
      exact hg'
  choose! F hF using step
  let f : ℕ → E := Nat.rec v F
  have hg (n : ℕ) : good n (f n) := by
    induction n with
    | zero => exact init
    | succ n ih => exact (hF n (f n) ih).2
  exact ⟨f, rfl, fun n ↦ (hF n (f n) (hg n)).1, fun n ↦ (hg n).2⟩

private theorem height_estimate_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀)
    (h0 : Disk W c δ H y r) (hSub : Metric.closedBall y r ⊆ U₀)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 8192)
    (hδ : δ ≤ s ^ 3 / 32) (hb : 0 < b) (hb' : b ≤ 1 / 64) (hdr : H * r ≤ s ^ 3 * b / 32)
    {v : E} (hv : ‖v‖ ≤ 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v, x - y⟫_ℝ| ≤ b * r) :
    ∃ w : E, ‖v - w‖ ≤ 64 * b ∧ ∀ x ∈ (surfaceVarifoldMass W).support,
      x ∈ Metric.ball y (r / 2) → |⟪w, x - y⟫_ℝ| ≤
        (65 * b * (Real.sqrt (2 / r) / s) * (2 / s ^ 2)) * Real.sqrt ‖x - y‖ * ‖x - y‖ := by
  obtain ⟨f, hf, hd, hg⟩ := iterate_improvement_on h h0 hSub hw hs hs' hδ hb hb' hdr hv ha
  have hs1 : s < 1 := by linarith
  obtain ⟨w, hw'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hs1 hd)
  have hl (n : ℕ) : ‖f n - w‖ ≤ 64 * b * s ^ n := by
    rw [← dist_eq_norm]
    refine (dist_le_of_le_geometric_of_tendsto _ _ hs1 hd hw' n).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hs1)]
    linarith only [mul_le_mul_of_nonneg_left (by linarith : s ≤ 1 / 2)
      (mul_nonneg hb.le (pow_nonneg hs.le n))]
  have he (n : ℕ) (x : E) (hx : x ∈ (surfaceVarifoldMass W).support)
      (hx' : x ∈ Metric.ball y ((s ^ n) ^ 2 * r)) :
      |⟪w, x - y⟫_ℝ| ≤ 65 * b * s ^ n * ((s ^ n) ^ 2 * r) := by
    have hdn := hg n x hx hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have heq : w = f n - (f n - w) := (sub_sub_cancel ..).symm
    rw [heq, inner_sub_left]
    refine (abs_sub _ _).trans ((add_le_add hdn ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hl n) hx'.le (norm_nonneg _) (by positivity)))).trans_eq ?_)
    ring
  refine ⟨w, by simpa [hf] using hl 0, ?_⟩
  intro x hx hx'
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  by_cases hz : x = y
  · simp [hz]
  obtain ⟨n, h1, h2, h3⟩ := scale_cover hs hs1
    (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hx'
  have hr := h0.radius
  apply (he n x hx (by rwa [Metric.mem_ball, dist_eq_norm])).trans
  calc
    _ ≤ 65 * b * ((Real.sqrt (2 / r) / s) * Real.sqrt ‖x - y‖) * ((2 / s ^ 2) * ‖x - y‖) := by gcongr
    _ = _ := by ring

private theorem uniform_disks_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hU₀ : U₀ ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd0 : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ c H R : ℝ, 0 < H ∧ 0 < R ∧ Metric.ball x R ⊆ U₀ ∧
      (∀ y ∈ Metric.ball x R, y ∈ (surfaceVarifoldMass W).support →
        Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 d)) ∧
      ∀ y ∈ (surfaceVarifoldMass W).support, y ∈ Metric.ball x R → Disk W c δ H y R := by
  let μ := surfaceVarifoldMass W
  let c := Real.pi * d / 3
  have hc : 0 < c := by unfold c; positivity
  have h1 : d < (3 + δ) * c / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    unfold c
    linarith only [mul_pos hd (mul_pos Real.pi_pos hd0)]
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_prod_iff.mp (h.eventually_ratio_lt hU₀ (hden.self_of_nhds hx) h1)
  obtain ⟨a, ha, ha'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU₀ (inter_mem hU hden))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  let R := min a (min 1 (b / 2))
  have hr : 0 < R := lt_min ha (lt_min zero_lt_one (half_pos hb))
  have hr' : R ≤ a := min_le_left ..
  have hrb : R < b := ((min_le_right ..).trans (min_le_right ..)).trans_lt (half_lt_self hb)
  refine ⟨c, ‖x‖ + 2, R, by positivity, hr,
    fun y hy ↦ (ha' (Metric.ball_subset_ball hr' hy)).1,
    fun y hy ↦ (ha' (Metric.ball_subset_ball hr' hy)).2.2, ?_⟩
  intro y hy hy'
  obtain ⟨_, hu, hdy⟩ := ha' (Metric.ball_subset_ball hr' hy')
  have hcd : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball y s) / s ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi * d)) := by
    apply ((hdy hy).const_mul Real.pi).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    dsimp only [μ]
    field_simp
  refine ⟨hy, hr, hc, ⟨hd.le, hd'⟩, ?_, ⟨Real.pi * d, ?_, hcd⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hy'
    have hr1 : R ≤ 1 := (min_le_right ..).trans (min_le_left ..)
    linarith [norm_sub_norm_le y x]
  · unfold c
    linarith
  · intro s hs
    have hh : μ.real (Metric.ball y s) / (Real.pi * s ^ 2) < (3 + δ) * c / Real.pi :=
      hUV (a := (y, s)) ⟨hu, hb' ⟨hs.1, hs.2.trans_lt hrb⟩⟩
    have hp := hs.1
    field_simp at hh
    exact hh.le.trans_eq (by ring)

private theorem initial_height_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hU₀ : U₀ ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ L : Submodule ℝ E, Module.finrank ℝ L = 2 ∧
      ∀ y ∈ (surfaceVarifoldMass W).support, y ∈ Metric.ball x r →
      ∀ v ∈ Lᗮ, ‖v‖ ≤ 1 → ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r →
        |⟪v, z - y⟫_ℝ| ≤ b * r := by
  have ht : Tendsto (fun _ : ℝ ↦ x) (𝓝[>] 0) (𝓝[(surfaceVarifoldMass W).support] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ hx⟩
  have hf := (ht.prodMk tendsto_id).eventually
    (h.uniformly_flat_of_constant_density hU₀ hx hd hden _ (isCompact_closedBall (0 : E) 2)
      ∅ (by simp) (half_pos hb))
  filter_upwards [hf, self_mem_nhdsWithin] with r hf' hr
  obtain ⟨P, hP, _, _⟩ := hf'
  obtain ⟨L, hL, he⟩ := P.property
  have hl : {z | P.val z = z} = (L : Set E) := by
    rw [← he]
    ext
    exact Submodule.starProjection_eq_self_iff
  rw [hl] at hP
  refine ⟨L, hL, ?_⟩
  intro y hy hy' v hv hv' z hz hz'
  have hr' : 0 < r := hr
  have h1 : y ∈ Metric.ball x (2 * r) := Metric.ball_subset_ball (by linarith) hy'
  have h2 : z ∈ Metric.ball x (2 * r) := Metric.mem_ball.mpr (by
    linarith [dist_triangle z y x, Metric.mem_ball.mp hy', Metric.mem_ball.mp hz'])
  have h3 := slab_of_near hr' hP hv hv' hy h1
  have h4 := slab_of_near hr' hP hv hv' hz h2
  rw [← sub_sub_sub_cancel_right z y x, inner_sub_right]
  exact (abs_sub _ _).trans ((add_le_add h4 h3).trans_eq (by ring))

private theorem exists_normal_control_on
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) (hU₀ : U₀ ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd0 : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    ∃ (L : Submodule ℝ E) (C ρ : ℝ), 0 < ρ ∧ Metric.ball x ρ ⊆ U₀ ∧
      NormalControl ((surfaceVarifoldMass W).support ∩ Metric.ball x ρ) L C ∧
      ∀ y ∈ Metric.ball x ρ, y ∈ (surfaceVarifoldMass W).support →
        Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 d) := by
  let s : ℝ := 1 / 8192
  let δ := s ^ 3 / 32
  let b : ℝ := 1 / 256
  have hs : 0 < s := by unfold s; norm_num
  have hb : 0 < b := by unfold b; norm_num
  obtain ⟨c, H, R, hH, hR, hRU, hdenR, hd⟩ := uniform_disks_on h hU₀ hx hd0 hden
    (by unfold δ; positivity : 0 < δ) (by unfold δ s; norm_num)
  obtain ⟨r, hr, hr', L, hL, hinit⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (half_pos hR))).and ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show 0 < s ^ 3 * b / 32 / H by positivity))).and
        (initial_height_on h hU₀ hx hd0 hden hb))).exists
  have hr0 := hr.1
  have hrR : r ≤ R := hr.2.le.trans (half_le_self hR.le)
  let C := 65 * b * (Real.sqrt (2 / r) / s) * (2 / s ^ 2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hcont : Continuous (fun t : ℝ ↦ C * Real.sqrt (2 * t)) := by fun_prop
  obtain ⟨ρ, hρ, hρ'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by positivity : 0 < r / 4))).and
    (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0) |>.eventually_lt_const
      (show C * Real.sqrt (2 * 0) < 1 / 4 by norm_num))).exists
  have hn : ρ < r := by linarith [hρ.2]
  have hρR : ρ ≤ R := hn.le.trans hrR
  let A := (surfaceVarifoldMass W).support ∩ Metric.ball x ρ
  have hdist' (y : E) (hy : y ∈ A) (z : E) (hz : z ∈ A) : ‖z - y‖ < 2 * ρ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z x y, dist_comm x y, Metric.mem_ball.mp hy.2, Metric.mem_ball.mp hz.2]
  refine ⟨L, C, ρ, hρ.1, (Metric.ball_subset_ball hρR).trans hRU, ⟨hL, hc, ?_, ?_⟩,
    fun y hy ↦ hdenR y (Metric.ball_subset_ball hρR hy)⟩
  · intro y hy z hz
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist' y hy z hz).le) hc).trans hρ'.le
  intro y hy v hv hv'
  have hy' : y ∈ Metric.ball x r := Metric.ball_subset_ball hn.le hy.2
  have hd' : Disk W c δ H y r :=
    (hd y hy.1 (Metric.ball_subset_ball hrR hy')).subdisk hr0 hrR
  have hSub_y : Metric.closedBall y r ⊆ U₀ := by
    refine (fun w hw ↦ hRU ?_)
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball] at hy' ⊢
    linarith [dist_triangle w y x, hr.2]
  have hw (z : E) (hz : z ∈ (surfaceVarifoldMass W).support) (hz' : z ∈ Metric.ball y r) :
      Disk W c δ H z r := by
    apply (hd z hz ?_).subdisk hr0 hrR
    rw [Metric.mem_ball]
    linarith [dist_triangle z y x, Metric.mem_ball.mp hy', Metric.mem_ball.mp hz', hr.2]
  obtain ⟨w, hvw, hw'⟩ := height_estimate_on h hd' hSub_y hw hs le_rfl le_rfl hb
    (by unfold b; norm_num) ((lt_div_iff₀' hH).mp hr'.2).le hv' (hinit y hy.1 hy' v hv hv')
  refine ⟨w, hvw.trans (by unfold b; norm_num), fun z hz ↦ hw' z hz.1 ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  linarith [hdist' y hy z hz, hρ.2]

end SurfaceHeight

open SurfaceHeight in
/-- Around any interior support point `x ∈ U₀` where `W` satisfies the weak
static shrinker equation on `U₀` and has locally constant positive ball density
`d > 0`, the support inside an open neighborhood `U ⊆ U₀` of `x` is a single
embedded orthogonal `C¹,¹ᐟ²` graph. -/
public theorem IsWeakStaticSurfaceShrinkerOn.exists_c1_half_graph_of_constant_density
    {W : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn W U₀) {x : E} (hU₀ : U₀ ∈ 𝓝 x)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {d : ℝ} (hd : 0 < d)
    (hden : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    ∃ (L : Submodule ℝ E) (U : Set E) (r K : ℝ) (F : L → E),
      let Ω := Metric.ball (L.orthogonalProjectionOnto x) r
      0 < r ∧ 0 ≤ K ∧ x ∈ U ∧ U ⊆ U₀ ∧
      IsOrthogonalSurfaceGraph (surfaceVarifoldMass W).support U L Ω F ∧
      ContDiffOn ℝ 1 F Ω ∧ LipschitzOnWith 2 F Ω ∧
      (∀ a ∈ Ω, Injective (fderiv ℝ F a)) ∧
      (∀ a ∈ Ω, ∀ b ∈ Ω, ‖fderiv ℝ F b - fderiv ℝ F a‖ ≤ K * Real.sqrt ‖b - a‖) ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, ‖F b - F a - fderiv ℝ F a (b - a)‖ ≤ K * Real.sqrt ‖b - a‖ * ‖b - a‖ := by
  let := h.1
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨L, C, ρ, hρ, hρU, hN, hc⟩ := exists_normal_control_on h hU₀ hx hd hden
  let A := (surfaceVarifoldMass W).support
  let B := A ∩ Metric.ball x ρ
  have hB : x ∈ B := ⟨hx, Metric.mem_ball_self hρ⟩
  have ht (y : E) (hy : y ∈ B) :
      ∃ T : Submodule ℝ E, Module.finrank ℝ T = 2 ∧ (T : Set E) ⊆ posTangentConeAt B y := by
    have he : posTangentConeAt B y = posTangentConeAt A y :=
      tangentConeAt_inter_nhds (Metric.isOpen_ball.mem_nhds hy.2)
    rw [he]
    have hUy : U₀ ∈ 𝓝 y := Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy.2) hρU
    apply h.exists_plane_le_posTangentConeAt hUy hy.1 hd
    filter_upwards [Metric.isOpen_ball.mem_nhds hy.2] with z hz
    exact hc z hz
  let π := L.orthogonalProjectionOnto
  let Ω := π '' B
  have ho : IsOpen Ω := projection_open Measure.isClosed_support Metric.isOpen_ball hN ht
  let F := invFunOn π B
  have hi : InjOn π B := projection_inj hN
  have hm : MapsTo F Ω B := fun _ ha ↦ (invFunOn_pos ha).1
  have hp (a : L) (ha : a ∈ Ω) : π (F a) = a := (invFunOn_pos ha).2
  have hC := hN.nonneg
  have hT (a : L) (ha : a ∈ Ω) (b : L) (hb : b ∈ Ω) :
      ‖F b - F a - fderiv ℝ F a (b - a)‖ ≤ 8 * C * Real.sqrt ‖b - a‖ * ‖b - a‖ := by
    obtain ⟨D, _, hd'⟩ := inverse_lift hN ht hm hp a ha
    rw [(hasDerivative ho ha hd').fderiv]
    exact hd' b hb
  have hF := contDiffOn_of_remainder ho (by positivity : 0 ≤ 8 * C) hT
  obtain ⟨R, hR, hR'⟩ := Metric.isOpen_iff.mp ho (π x) (mem_image_of_mem π hB)
  let r := R / 3
  let V := Metric.ball (π x) r
  have hr : 0 < r := by unfold r; positivity
  have hv : V ⊆ Ω := (Metric.ball_subset_ball (by unfold r; linarith : r ≤ R)).trans hR'
  have hv' : Metric.ball (π x) (3 * r) ⊆ Ω := by
    rwa [show 3 * r = R by unfold r; ring]
  let U := Metric.ball x ρ ∩ π ⁻¹' V
  have hxU : x ∈ U := ⟨hB.2, Metric.mem_ball_self hr⟩
  have hUU₀ : U ⊆ U₀ := inter_subset_left.trans hρU
  have hG : IsOrthogonalSurfaceGraph A U L V F := by
    refine ⟨hN.dim, Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage π.continuous),
      Metric.isOpen_ball, ?_, fun a ha ↦ hp a (hv ha)⟩
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hma := hm (hv ha)
      exact ⟨hma.1, hma.2, by change π (F a) ∈ V; rwa [hp a (hv ha)]⟩
    · intro hy
      exact ⟨π y, hy.2.2, hi.leftInvOn_invFunOn ⟨hy.1, hy.2.1⟩⟩
  have hFV := hF.mono hv
  refine ⟨L, U, r, 6 * (8 * C), F, hr, by positivity, hxU, hUU₀, hG, hFV, ?_, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have hd' := hN.dist_le (hm (hv hb)) (hm (hv ha))
    change dist (F a) (F b) ≤ 2 * dist (π (F a)) (π (F b)) at hd'
    rw [hp a (hv ha), hp b (hv hb)] at hd'
    simpa using hd'
  · exact fun a ha ↦ ((hG.projection hFV).2 a ha).2.2.2
  · exact fun _ ha _ hb ↦ on_inner_ball (by positivity) hT hv' ha hb
  · intro a ha b hb
    exact (hT a (hv ha) b (hv hb)).trans (by
      linarith only [mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg ‖b - a‖)) (norm_nonneg (b - a))])

end LeanGeometry.Ilmanen1995
