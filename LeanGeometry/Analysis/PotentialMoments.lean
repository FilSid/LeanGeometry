module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanGeometry.Analysis.TransitionBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moments of the potential from smooth drift tests

In Xu–Zhang §4 the drift of φ is 2n − 2f and its gradient pairs with
the gradient of f to give 2f. On a finite measure space the resulting
scalar tests suffice to control the first and second moments of f.
We use the radii j + 1 and the cutoff θ(t) = smoothTransition (2 − t).
-/

public section
namespace LeanGeometry
open Filter MeasureTheory Real Set
open scoped ContDiff Topology ENNReal

namespace PotentialMoments

private noncomputable def radius (j : ℕ) : ℝ := j + 1

private theorem radius_pos (j : ℕ) : 0 < radius j :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one

private theorem radius_mono : Monotone radius :=
  fun _ _ h ↦ add_le_add_left (Nat.cast_le.mpr h) _

private theorem radius_tendsto : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

private noncomputable def θ (j : ℕ) (t : ℝ) : ℝ :=
  smoothTransition (2 - t / radius j)

private theorem smooth (j : ℕ) : ContDiff ℝ ∞ (θ j) :=
  (smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.div_const _))

private theorem mono {t : ℝ} (ht : 0 ≤ t) : Monotone (fun j ↦ θ j t) :=
  fun i _ hij ↦ smoothTransition.monotone
    (sub_le_sub_left (div_le_div_of_nonneg_left ht (radius_pos i) (radius_mono hij)) _)

private theorem deriv_nonpos (j : ℕ) (t : ℝ) : deriv (θ j) t ≤ 0 := by
  have h : Antitone (θ j) := fun _ _ h ↦ smoothTransition.monotone
    (sub_le_sub_left (div_le_div_of_nonneg_right h (radius_pos j).le) _)
  exact h.deriv_nonpos

private theorem one {j : ℕ} {t : ℝ} (h : t ≤ radius j) : θ j t = 1 :=
  smoothTransition.one_of_one_le (by linarith only [(div_le_one (radius_pos j)).mpr h])

private theorem zero {j : ℕ} {t : ℝ} (h : 2 * radius j ≤ t) : θ j t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ (radius_pos j)).mpr h))

private theorem deriv_zero {j : ℕ} {t : ℝ} (h : 2 * radius j < t) :
    deriv (θ j) t = 0 := by
  have he : θ j =ᶠ[𝓝 t] fun _ ↦ 0 := (lt_mem_nhds h).mono fun _ hs ↦ zero hs.le
  rw [he.deriv_eq, deriv_const]

private theorem tail_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
    |deriv (θ j) t * t| ≤ if radius j ≤ t then 2 * M else 0 := by
  obtain ⟨M, hM, hb⟩ := exists_deriv_smoothTransition_bound
  refine ⟨M, hM, fun j t ht ↦ ?_⟩
  split
  next _ =>
    rcases le_or_gt t (2 * radius j) with ht' | ht'
    · let u := 2 - t / radius j
      have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff (n := ⊤)
      have hd : deriv (θ j) t = -(deriv smoothTransition u / radius j) := by
        have hd := ((hs.differentiable (by simp) u).hasDerivAt.comp t
          (((hasDerivAt_id' t).div_const (radius j)).const_sub 2)).deriv
        unfold θ
        simpa only [Function.comp_def, mul_neg, mul_one_div, u] using hd
      rw [hd, neg_mul, abs_neg, div_mul_eq_mul_div, mul_div_assoc,
        abs_of_nonneg (mul_nonneg (hb u).1 (div_nonneg ht (radius_pos j).le)), mul_comm 2 M]
      exact mul_le_mul (hb u).2 ((div_le_iff₀ (radius_pos j)).mpr ht')
        (div_nonneg ht (radius_pos j).le) hM
    · rw [deriv_zero ht', zero_mul, abs_zero]
      exact mul_nonneg zero_le_two hM
  next h =>
    have he : θ j =ᶠ[𝓝 t] fun _ ↦ 1 :=
      (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hs ↦ one hs.le
    rw [he.deriv_eq, deriv_const, zero_mul, abs_zero]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}

private theorem integrable_test (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} (hg : Continuous g) {j : ℕ} (hz : ∀ t, 2 * radius j < t → g t = 0) :
    Integrable (fun x ↦ g (f x)) μ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * radius j)).exists_bound_of_continuousOn
    hg.continuousOn
  apply (integrable_const B).mono' (hg.measurable.comp hm).aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  rcases le_or_gt (f x) (2 * radius j) with h | h
  · exact hB (f x) ⟨hf x, h⟩
  · rw [Function.comp_apply, hz _ h, norm_zero]
    exact (norm_nonneg _).trans (hB 0 ⟨le_rfl, mul_nonneg zero_le_two (radius_pos j).le⟩)

private theorem tail_tendsto (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (hi : ∀ j, Integrable (fun x ↦ deriv (θ j) (f x) * f x) μ) :
    Tendsto (fun j ↦ ∫ x, deriv (θ j) (f x) * f x ∂μ) atTop (𝓝 0) := by
  let s (j : ℕ) := {x | radius j ≤ f x}
  have hs (j : ℕ) : MeasurableSet (s j) := measurableSet_le measurable_const hm
  have hanti : Antitone s := fun _ _ h _ hx ↦ le_trans (radius_mono h) hx
  have he : (⋂ j, s j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨j, hj⟩ := (radius_tendsto.eventually (eventually_gt_atTop (f x))).exists
    exact hj.not_ge (mem_iInter.mp hx j)
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := s)
    (fun j ↦ (hs j).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at hlim
  have hreal : Tendsto (fun j ↦ μ.real (s j)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨M, -, hb⟩ := tail_bound
  have hbound (j : ℕ) :
      |∫ x, deriv (θ j) (f x) * f x ∂μ| ≤ μ.real (s j) * (2 * M) := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono (hi j).abs ((integrable_const (2 * M)).indicator (hs j))
      (fun x ↦ show |deriv (θ j) (f x) * f x| ≤ (s j).indicator (fun _ ↦ 2 * M) x by
        simpa only [s, indicator, mem_ofPred_eq] using hb j (f x) (hf x))
    rwa [integral_indicator (hs j), setIntegral_const, smul_eq_mul] at h
  have ht := hreal.mul_const (2 * M)
  rw [zero_mul] at ht
  exact squeeze_zero_norm (fun j ↦ by rw [Real.norm_eq_abs]; exact hbound j) ht

omit [IsFiniteMeasure μ] in
private theorem monotone_limit (hf : ∀ x, 0 ≤ f x) {g : X → ℝ} (hm : Measurable g)
    (hg : ∀ x, 0 ≤ g x) {B : ℝ} (hi : ∀ j, Integrable (fun x ↦ θ j (f x) * g x) μ)
    (hb : ∀ j, (∫ x, θ j (f x) * g x ∂μ) ≤ B) :
    Integrable g μ ∧ Tendsto (fun j ↦ ∫ x, θ j (f x) * g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hn (j : ℕ) : 0 ≤ᵐ[μ] (fun x ↦ θ j (f x) * g x) :=
    .of_forall fun x ↦ mul_nonneg (smoothTransition.nonneg _) (hg x)
  have ht : Tendsto (fun j ↦ ∫⁻ x, ENNReal.ofReal (θ j (f x) * g x) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun j ↦ (hi j).1.aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ h ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mono (hf x) h) (hg x))) (.of_forall fun x ↦ ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [radius_tendsto.eventually (eventually_ge_atTop (f x))] with j hj
    rw [one hj, one_mul]
  have hbound : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal B := by
    apply le_of_tendsto ht
    refine .of_forall fun j ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (hn j)]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have hfin := hbound.trans_lt ENNReal.ofReal_lt_top
  have hg' : 0 ≤ᵐ[μ] g := .of_forall hg
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hg').mpr hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg' hm.aestronglyMeasurable]
  apply ((ENNReal.tendsto_toReal hfin.ne).comp ht).congr
  intro j
  exact (integral_eq_lintegral_of_nonneg_ae (hn j) (hi j).1).symm

omit [IsFiniteMeasure μ] in
private theorem balance {u v w H : X → ℝ} (c : ℝ) (hu : Integrable u μ)
    (hv : Integrable v μ) (hw : Integrable w μ) (h : (∫ x, H x ∂μ) = 0)
    (he : ∀ x, H x = 2 * (c * u x + w x - v x)) :
    (∫ x, v x ∂μ) = c * (∫ x, u x ∂μ) + ∫ x, w x ∂μ := by
  rw [funext he, integral_const_mul, integral_sub ((hu.const_mul c).fun_add hw) hv,
    integral_add (hu.const_mul c) hw, integral_const_mul] at h
  linarith only [h]

end PotentialMoments

open PotentialMoments

/-- Testing the potential drift equation with the cutoff and then with f
times the cutoff gives both finite moments. The scalar tests incorporate
the gradient pairing 2f. They need only vanish for large arguments. -/
theorem potential_moments_of_smooth_tests {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {n : ℝ} {f : X → ℝ}
    (hn : 0 ≤ n) (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      (∫ x, η (f x) * (2 * n - 2 * f x) + deriv η (f x) * (2 * f x) ∂μ) = 0) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
    Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1) * μ.real univ := by
  have h₀ (j : ℕ) : Integrable (fun x ↦ θ j (f x)) μ :=
    integrable_test hm hf (smooth j).continuous (j := j) fun _ h ↦ zero h.le
  have h₁ (j : ℕ) : Integrable (fun x ↦ θ j (f x) * f x) μ :=
    integrable_test hm hf ((smooth j).continuous.fun_mul continuous_id') (j := j)
      fun _ h ↦ by rw [zero h.le, zero_mul]
  have hd (j : ℕ) : Integrable (fun x ↦ deriv (θ j) (f x) * f x) μ :=
    integrable_test hm hf (((smooth j).continuous_deriv (by simp)).fun_mul continuous_id') (j := j)
      fun _ h ↦ by rw [deriv_zero h, zero_mul]
  -- First test, with θ(f/R).
  have first (j : ℕ) : (∫ x, θ j (f x) * f x ∂μ) =
      n * (∫ x, θ j (f x) ∂μ) + ∫ x, deriv (θ j) (f x) * f x ∂μ := by
    refine balance n (h₀ j) (h₁ j) (hd j)
      (htest (θ j) (smooth j) ⟨2 * radius j, fun _ h ↦ zero h⟩) (fun x ↦ ?_)
    ring
  have mass (j : ℕ) : (∫ x, θ j (f x) ∂μ) ≤ μ.real univ := by
    have h := integral_mono (h₀ j) (integrable_const (1 : ℝ)) (fun _ ↦ smoothTransition.le_one _)
    rwa [integral_const, smul_eq_mul, mul_one] at h
  have bound (j : ℕ) : (∫ x, θ j (f x) * f x ∂μ) ≤ n * μ.real univ := by
    rw [first]
    exact (add_le_of_nonpos_right (integral_nonpos
      (fun x ↦ mul_nonpos_of_nonpos_of_nonneg (deriv_nonpos _ _) (hf x)))).trans
        (mul_le_mul_of_nonneg_left (mass j) hn)
  have hlim : Tendsto (fun j ↦ ∫ x, θ j (f x) ∂μ) atTop (𝓝 (μ.real univ)) := by
    have h := integral_tendsto_of_tendsto_of_monotone (μ := μ) h₀ (integrable_const (1 : ℝ))
      (.of_forall fun x ↦ mono (hf x)) (.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((radius_tendsto.eventually (eventually_ge_atTop (f x))).mono fun _ h ↦ (one h).symm))
    rwa [integral_const, smul_eq_mul, mul_one] at h
  obtain ⟨hi, ht⟩ := monotone_limit hf hm hf h₁ bound
  have he : (∫ x, f x ∂μ) = n * μ.real univ := by
    have h := (hlim.const_mul n).add (tail_tendsto hm hf hd)
    rw [add_zero] at h
    exact tendsto_nhds_unique ht (h.congr (fun j ↦ (first j).symm))
  -- Second test, with f θ(f/R).
  have h₂ (j : ℕ) : Integrable (fun x ↦ θ j (f x) * f x ^ 2) μ :=
    integrable_test hm hf ((smooth j).continuous.fun_mul (continuous_id'.pow 2)) (j := j)
      fun _ h ↦ by rw [zero h.le, zero_mul]
  have second (j : ℕ) : (∫ x, θ j (f x) * f x ^ 2 ∂μ) =
      (n + 1) * (∫ x, θ j (f x) * f x ∂μ) + ∫ x, deriv (θ j) (f x) * f x ^ 2 ∂μ := by
    have hd' : Integrable (fun x ↦ deriv (θ j) (f x) * f x ^ 2) μ :=
      integrable_test hm hf
        (((smooth j).continuous_deriv (by simp)).fun_mul (continuous_id'.pow 2)) (j := j)
        fun _ h ↦ by rw [deriv_zero h, zero_mul]
    refine balance (n + 1) (h₁ j) (h₂ j) hd'
      (htest (fun t ↦ t * θ j t) (contDiff_id.mul (smooth j))
        ⟨2 * radius j, fun _ h ↦ by rw [zero h, mul_zero]⟩) (fun x ↦ ?_)
    have hθ := ((smooth j).differentiable (by simp) (f x)).hasDerivAt
    rw [((hasDerivAt_id' (f x)).fun_mul hθ).deriv]
    ring
  have bound₂ (j : ℕ) : (∫ x, θ j (f x) * f x ^ 2 ∂μ) ≤ (n + 1) * ∫ x, f x ∂μ := by
    rw [second]
    refine (add_le_of_nonpos_right (integral_nonpos (fun x ↦
      mul_nonpos_of_nonpos_of_nonneg (deriv_nonpos _ _) (sq_nonneg _)))).trans ?_
    exact mul_le_mul_of_nonneg_left (integral_mono (h₁ j) hi (fun x ↦
      mul_le_of_le_one_left (hf x) (smoothTransition.le_one _))) (add_nonneg hn zero_le_one)
  obtain ⟨hi₂, ht₂⟩ := monotone_limit hf (hm.pow_const 2) (fun x ↦ sq_nonneg _) h₂ bound₂
  refine ⟨hi, he, hi₂, (le_of_tendsto ht₂ (.of_forall bound₂)).trans_eq ?_⟩
  rw [he]
  ring

/-- The potential cutoffs used in the moment estimates also work for
the exponential tests. They increase to one on the nonnegative half-line,
with uniformly bounded derivatives which eventually vanish at each point. -/
theorem exists_smooth_potential_cutoffs :
    ∃ (η : ℕ → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ j, ContDiff ℝ ∞ (η j) ∧ (∃ b, ∀ t, b ≤ t → η j t = 0) ∧
        ∀ t, 0 ≤ t → η j t ∈ Icc (0 : ℝ) 1 ∧ |deriv (η j) t| ≤ M) ∧
      ∀ t, 0 ≤ t → Monotone (fun j ↦ η j t) ∧
        ∀ᶠ j in atTop, η j t = 1 ∧ deriv (η j) t = 0 := by
  obtain ⟨M, hM, hb⟩ := tail_bound
  have hd {j : ℕ} {t : ℝ} (h : t < radius j) : deriv (θ j) t = 0 := by
    have he : θ j =ᶠ[𝓝 t] fun _ ↦ 1 := (gt_mem_nhds h).mono fun _ hs ↦ one hs.le
    rw [he.deriv_eq, deriv_const]
  refine ⟨θ, 2 * M, mul_nonneg zero_le_two hM, fun j ↦
    ⟨smooth j, ⟨2 * radius j, fun _ h ↦ zero h⟩, fun t ht ↦
      ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_⟩⟩,
    fun t ht ↦ ⟨mono ht, ?_⟩⟩
  · rcases lt_or_ge t (radius j) with h | h
    · rw [hd h, abs_zero]
      exact mul_nonneg zero_le_two hM
    · have h₁ : 1 ≤ radius j := le_add_of_nonneg_left (Nat.cast_nonneg j)
      have h₂ := hb j t ht
      rw [ite_eq_left h, abs_mul, abs_of_nonneg ht] at h₂
      exact (le_mul_of_one_le_right (abs_nonneg _) (h₁.trans h)).trans h₂
  · filter_upwards [radius_tendsto.eventually (eventually_gt_atTop t)] with j hj
    exact ⟨one hj.le, hd hj⟩

end LeanGeometry
