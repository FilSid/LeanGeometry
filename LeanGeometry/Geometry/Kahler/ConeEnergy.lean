module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Weighted energy rigidity on a punctured space

For the potentials in Xu–Zhang §4, write `u = φ - f`, `U = |∇u|²`,
`G = |∇f|²` and `d = 2n - κ`. The argument starts from the weak equation
for products η(f) ψ(u). It uses a single family of exponential tests after
showing that the drift Laplacian of u vanishes. No global energy of u
or moments of f are assumed. Construction of the potential and proof of
the weak equation across the singular set are separate problems.
-/

public section
namespace LeanGeometry.Kahler
open MeasureTheory Set Real Filter
open scoped Topology ContDiff

private noncomputable def cutoff (t : ℝ) : ℝ := smoothTransition (2 - t)

private theorem smooth_cutoff : ContDiff ℝ ∞ cutoff :=
  (smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)

private theorem cutoff_zero {t : ℝ} (h : 2 ≤ t) : cutoff t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

private theorem cutoff_one {t : ℝ} (h : t ≤ 1) : cutoff t = 1 :=
  smoothTransition.one_of_one_le (by linarith only [h])

private theorem deriv_cutoff_zero {t : ℝ} (h : t < 1) : deriv cutoff t = 0 := by
  have he : cutoff =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [gt_mem_nhds h] with s hs using cutoff_one (le_of_lt hs)
  rw [he.deriv_eq, deriv_const]

private theorem cutoff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
    0 ≤ -deriv cutoff t ∧ -deriv cutoff t ≤ C ∧ (2 < t → deriv cutoff t = 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (smooth_cutoff.continuous_deriv (by simp)).continuousOn
  have hc := (norm_nonneg _).trans (hC 1 ⟨le_rfl, one_le_two⟩)
  have ha : Antitone cutoff := fun _ _ h ↦ smoothTransition.monotone (sub_le_sub_left h _)
  have hz (t : ℝ) (ht : 2 < t) : deriv cutoff t = 0 := by
    have he : cutoff =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds ht] with s hs using cutoff_zero (le_of_lt hs)
    rw [he.deriv_eq, deriv_const]
  refine ⟨C, hc, fun t ↦ ⟨neg_nonneg.mpr ha.deriv_nonpos, ?_, hz t⟩⟩
  rcases lt_or_ge t 1 with ht | ht
  · rwa [deriv_cutoff_zero ht, neg_zero]
  rcases le_or_gt t 2 with ht' | ht'
  · simpa only [Real.norm_eq_abs, abs_of_nonpos ha.deriv_nonpos] using hC t ⟨ht, ht'⟩
  · rwa [hz t ht', neg_zero]

private theorem deriv_rescaled (R t : ℝ) :
    deriv (fun s ↦ cutoff (s / R)) t = deriv cutoff (t / R) / R := by
  have he := ((smooth_cutoff.differentiable (by simp) (t / R)).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const R)).deriv
  simpa only [Function.comp_def, mul_one_div] using he

private theorem deriv_test {R : ℝ} (hR : 0 < R) (t : ℝ) :
    deriv (fun s ↦ -R * exp (-s / R)) t = exp (-t / R) := by
  refine (((hasDerivAt_id' t).neg.div_const R).exp.const_mul (-R)).deriv.trans ?_
  simp only [Pi.neg_apply]
  field_simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A one-sided dominated convergence argument. Only the negative part
of the signed divergence terms needs an integrable majorant. -/
private theorem energy_zero [TopologicalSpace X] [OpensMeasurableSpace X]
    [μ.IsOpenPosMeasure] {U B : X → ℝ} {H : ℝ → X → ℝ}
    (hc : Continuous U) (hU : ∀ x, 0 ≤ U x) (hi : Integrable B μ)
    (hB : ∀ x, 0 ≤ B x)
    (hm : ∀ R, 0 < R → Integrable (H R) μ ∧ (∫ x, H R x ∂μ) = 0)
    (hb : ∀ R, 0 < R → ∀ x, -B x ≤ H R x)
    (ht : ∀ x, Tendsto (fun R ↦ H R x) atTop (𝓝 (U x))) :
    ∀ x, U x = 0 := by
  let K (R : ℝ) (x : X) := min 1 (H R x)
  have hK {R : ℝ} (hR : 0 < R) : Integrable (K R) μ :=
    (integrable_const (1 : ℝ)).inf (hm R hR).1
  have lim : Tendsto (fun R ↦ ∫ x, K R x ∂μ) atTop (𝓝 (∫ x, min 1 (U x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 1 + B x)
      ((eventually_gt_atTop 0).mono fun _ hR ↦ (hK hR).1) ?_
      ((integrable_const 1).add hi)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.min (ht x))
    filter_upwards [eventually_gt_atTop 0] with R hR
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain hx := hB x
    exact ⟨le_min (by linarith only [hx]) (by linarith only [hb R hR x]),
      (min_le_left _ _).trans (le_add_of_nonneg_right hx)⟩
  have hn : (∫ x, min 1 (U x) ∂μ) ≤ 0 := by
    apply le_of_tendsto lim
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact (integral_mono (hK hR) (hm R hR).1 (fun x ↦ min_le_right _ _)).trans
      (hm R hR).2.le
  intro x
  by_contra hx
  have hcont : Continuous (fun y ↦ min 1 (U y)) := continuous_const.min hc
  have hnn (y : X) := le_min zero_le_one (hU y)
  have hint : Integrable (fun y ↦ min 1 (U y)) μ := by
    apply (integrable_const 1).mono' hcont.aestronglyMeasurable
    exact Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (hnn y)).le.trans (min_le_left _ _)
  exact hn.not_gt (integral_pos_of_integrable_nonneg_ne_zero (x := x) hcont hint hnn
    (lt_min zero_lt_one ((hU x).lt_of_ne (Ne.symm hx))).ne')

private theorem evolution_bound {R C t g d : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hC : 0 ≤ C) (hc : 0 ≤ -deriv cutoff (t / R) ∧ -deriv cutoff (t / R) ≤ C ∧
      (2 < t / R → deriv cutoff (t / R) = 0)) :
    ‖cutoff (t / R) * d + deriv cutoff (t / R) / R * (2 * t - g)‖ ≤
      |d| + C * (4 + g) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ cutoff (t / R) from
      smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg d) (smoothTransition.le_one _)
  have hR' := zero_lt_one.trans_le hR
  rcases le_or_gt (t / R) 2 with h | h
  · rw [div_mul_eq_mul_div, mul_div_assoc, Real.norm_eq_abs, abs_mul,
      abs_of_nonpos (neg_nonneg.mp hc.1)]
    refine mul_le_mul hc.2.1 ?_ (abs_nonneg _) hC
    rw [sub_div, mul_div_assoc]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg zero_le_two (div_nonneg ht hR'.le))]
      linarith only [h]
    · rw [abs_of_nonneg (div_nonneg hg hR'.le)]
      exact div_le_self hg hR
  · rw [hc.2.2 h, zero_div, zero_mul, norm_zero]
    exact mul_nonneg hC (by linarith only [hg])

private theorem signed_energy_bound {R C t g u v : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (hg : 0 ≤ g) (hu : -t ≤ u) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hc : 0 ≤ -deriv cutoff (t / R) ∧ -deriv cutoff (t / R) ≤ C ∧
      (2 < t / R → deriv cutoff (t / R) = 0)) :
    -(C * exp 2 * g) ≤ cutoff (t / R) * exp (-u / R) * v +
      -deriv cutoff (t / R) * exp (-u / R) * (2 * t - g) := by
  refine le_add_of_nonneg_of_le
    (mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (exp_pos _).le) hv) ?_
  have he : -deriv cutoff (t / R) * exp (-u / R) ≤ C * exp 2 := by
    rcases le_or_gt (t / R) 2 with h | h
    · exact mul_le_mul hc.2.1
        (exp_le_exp.mpr ((div_le_div_of_nonneg_right (neg_le.mp hu) hR.le).trans h))
        (exp_pos _).le hC
    · rw [hc.2.2 h, neg_zero, zero_mul]
      exact mul_nonneg hC (exp_pos _).le
  rw [mul_sub]
  have hp := mul_nonneg (mul_nonneg hc.1 (exp_pos (-u / R)).le) (mul_nonneg zero_le_two ht)
  linarith only [hp, mul_le_mul_of_nonneg_right he hg]

/-- Weighted energy rigidity from integration by parts with smooth product tests.
Here `f` is nonnegative, `u ≥ -f`, and `G`, `U` denote the squared gradient
norms of `f`, `u`. The test identity expresses `Δ_f u = d` and
`⟪∇f, ∇u⟫ = 2f - G`. It suffices to know finite energy for `f`.
The measure on the regular locus has finite nonzero mass and full support. -/
theorem drift_and_energy_eq_zero_of_smooth_tests [TopologicalSpace X]
    [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [NeZero μ]
    {f u G U : X → ℝ} {d : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, -f x ≤ u x)
    (hg : ∀ x, 0 ≤ G x) (hi : Integrable G μ) (hc : Continuous U) (hU : ∀ x, 0 ≤ U x)
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (u x) * d +
        deriv η (f x) * ψ (u x) * (2 * f x - G x) + η (f x) * deriv ψ (u x) * U x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    d = 0 ∧ ∀ x, U x = 0 := by
  obtain ⟨C,hC,hb⟩ := cutoff_bound
  have hη (R : ℝ) : ContDiff ℝ ∞ (fun t ↦ cutoff (t / R)) :=
    smooth_cutoff.comp (contDiff_id.div_const R)
  have hs (R : ℝ) (hR : 0 < R) : ∃ b, ∀ t, b ≤ t → cutoff (t / R) = 0 :=
    ⟨2 * R, fun _ ht ↦ cutoff_zero ((le_div_iff₀ hR).mpr ht)⟩
  have ht (x : X) : ∀ᶠ R : ℝ in atTop, cutoff (f x / R) = 1 ∧ deriv cutoff (f x / R) = 0 := by
    filter_upwards [eventually_gt_atTop (f x)] with R hR
    have h := (div_lt_one ((hf x).trans_lt hR)).mpr hR
    exact ⟨cutoff_one h.le, deriv_cutoff_zero h⟩
  -- First test with the rescaled cutoff alone.
  have hd : d = 0 := by
    let A (R : ℝ) (x : X) := cutoff (f x / R) * d +
      deriv cutoff (f x / R) / R * (2 * f x - G x)
    have hA (R : ℝ) (hR : 0 < R) : Integrable (A R) μ ∧ (∫ x, A R x ∂μ) = 0 := by
      simpa only [A, deriv_rescaled, deriv_const, mul_one, mul_zero, zero_mul, add_zero]
        using htest _ (fun _ ↦ 1) (hη R) contDiff_const (hs R hR)
    have hlim : Tendsto (fun R ↦ ∫ x, A R x ∂μ) atTop (𝓝 (∫ _ : X, d ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |d| + C * (4 + G x))
        ((eventually_gt_atTop 0).mono fun R hR ↦ (hA R hR).1.1) ?_
        ((integrable_const _).add (((integrable_const _).add hi).const_mul C)) ?_
      · filter_upwards [eventually_ge_atTop 1] with R hR
        exact Eventually.of_forall fun x ↦ evolution_bound hR (hf x) (hg x) hC (hb _)
      · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [ht x] with R h
        simp only [A, h.1, h.2, one_mul, zero_div, zero_mul, add_zero]
    have he := tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : ℝ)) |>.congr'
      ((eventually_gt_atTop 0).mono fun R hR ↦ (hA R hR).2.symm))
    rw [integral_const, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (measureReal_univ_pos (μ := μ)).ne'
  refine ⟨hd, ?_⟩
  subst d
  -- Now test with the same cutoff times -R exp(-u/R).
  let H (R : ℝ) (x : X) := cutoff (f x / R) * exp (-u x / R) * U x +
    -deriv cutoff (f x / R) * exp (-u x / R) * (2 * f x - G x)
  refine energy_zero (H := H) hc hU (hi.const_mul (C * exp 2))
    (fun x ↦ mul_nonneg (mul_nonneg hC (exp_pos _).le) (hg x)) ?_ ?_ ?_
  · intro R hR
    have hψ : ContDiff ℝ ∞ (fun s ↦ -R * exp (-s / R)) :=
      contDiff_const.mul (contDiff_id.neg.div_const R).exp
    have hw := htest _ _ (hη R) hψ (hs R hR)
    have he : H R = fun x ↦ deriv cutoff (f x / R) / R * (-R * exp (-u x / R)) *
        (2 * f x - G x) + cutoff (f x / R) * exp (-u x / R) * U x := by
      funext x
      unfold H
      rw [add_comm, ← mul_assoc (_ / R) (-R) _, mul_neg, div_mul_cancel₀ _ hR.ne']
    rw [he]
    simpa only [deriv_rescaled, deriv_test hR, mul_zero, zero_add] using hw
  · exact fun R hR x ↦ signed_energy_bound hR (hf x) (hg x) (hu x) (hU x) hC (hb _)
  · intro x
    have he : Tendsto (fun R : ℝ ↦ exp (-u x / R)) atTop (𝓝 1) :=
      tendsto_exp_nhds_zero_nhds_one.comp (tendsto_const_nhds.div_atTop tendsto_id)
    have hl := he.mul (tendsto_const_nhds (x := U x))
    rw [one_mul] at hl
    apply hl.congr'
    filter_upwards [ht x] with R h
    simp only [H, h.1, h.2, one_mul, neg_zero, zero_mul, add_zero]

/-- Weighted energy rigidity for a weak equation tested against all C¹ products. -/
theorem drift_and_energy_eq_zero_of_product_tests [TopologicalSpace X]
    [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [NeZero μ]
    {f u G U : X → ℝ} {d : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, -f x ≤ u x)
    (hg : ∀ x, 0 ≤ G x) (hi : Integrable G μ) (hc : Continuous U) (hU : ∀ x, 0 ≤ U x)
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ 1 η → ContDiff ℝ 1 ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (u x) * d +
        deriv η (f x) * ψ (u x) * (2 * f x - G x) + η (f x) * deriv ψ (u x) * U x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    d = 0 ∧ ∀ x, U x = 0 :=
  drift_and_energy_eq_zero_of_smooth_tests (d := d) hf hu hg hi hc hU
    (fun η ψ hη hψ ↦ htest η ψ (hη.of_le (by simp)) (hψ.of_le (by simp)))

end LeanGeometry.Kahler
