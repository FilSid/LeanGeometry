module

public import LeanGeometry.Ilmanen1995.AnnularSliceWinding
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Long spherical arcs and projected turns

Ilmanen (1995), Lemma 12, p. 26. Only the projected trace on the given
arc has to avoid zero. Count distinct parameters reaching the initial ray
before requiring a closed traversal or any upper bound on its length.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set

private theorem exists_arc_argument {z : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hz : ContDiff ℝ 1 z) (hne : ∀ t ∈ Icc u v, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t ∈ Icc u v, (‖z t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = z t ∧
        HasDerivAt θ (deriv z t / z t).im t := by
  let p := fun t ↦ max u (min t v)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hm (t : ℝ) : p t ∈ Icc u v :=
    ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩
  let V := fun t ↦ deriv z (p t) / z (p t)
  have he (t : ℝ) (ht : t ∈ Icc u v) : V t = deriv z t / z t := by
    dsimp [V, p]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hv : Continuous V := ((hz.continuous_deriv le_rfl).comp hp).div
    (hz.continuous.comp hp) (fun t ↦ hne _ (hm t))
  let F : ℝ → ℂ := fun t ↦ Complex.log (z u) + ∫ s in u..t, V s
  have hF (t : ℝ) : HasDerivAt F (V t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable u t)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt).const_add _
  have hc (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivAt (fun s ↦ Complex.exp (F s) / z s) 0 t := by
    have hd := (hF t).cexp.div (hz.differentiable one_ne_zero t).hasDerivAt (hne t ht)
    rw [mul_assoc, he _ ht, div_mul_cancel₀ _ (hne t ht), sub_self, zero_div] at hd
    exact hd
  have hexp (t : ℝ) (ht : t ∈ Icc u v) : Complex.exp (F t) = z t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := t)
      (f := fun s ↦ Complex.exp (F s) / z s) (f' := fun _ ↦ (0 : ℂ))
      (fun s hs ↦ hc s (Icc_subset_Icc_right ht.2
        (by rwa [uIcc_of_le ht.1] at hs))) intervalIntegrable_const
    have h0 : F u = Complex.log (z u) := by simp [F]
    rw [h0, Complex.exp_log (hne u (left_mem_Icc.mpr huv)),
      div_self (hne u (left_mem_Icc.mpr huv))] at h
    apply (div_eq_one_iff_eq (hne _ ht)).mp
    exact sub_eq_zero.mp (h.symm.trans (by simp))
  refine ⟨fun t ↦ (F t).im, Complex.continuous_im.comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt), fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hn : ‖z t‖ = Real.exp (F t).re := by rw [← Complex.norm_exp, hexp _ ht]
    rw [hn, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, hexp _ ht]
  · rw [← he t ht]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hF t)

/-- A lower bound on angular speed forces projected angular displacement,
and each further full turn gives a new parameter on the initial ray. -/
public theorem exists_arc_turns {z : ℝ → ℂ} {u v : ℝ} {B : ℝ → ℝ} (huv : u ≤ v)
    (hz : ContDiff ℝ 1 z) (hne : ∀ t ∈ Icc u v, z t ≠ 0)
    (hB : Continuous B) (hb : ∀ t ∈ Icc u v, 0 < B t ∧ B t ≤ |(deriv z t / z t).im|) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t ∈ Icc u v, (‖z t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = z t) ∧
      (∫ t in u..v, B t) ≤ |θ v - θ u| ∧
      ∀ n : ℕ, n * (2 * Real.pi) ≤ |θ v - θ u| →
        ∃ τ : Fin (n + 1) → ℝ, Injective τ ∧ ∀ i, τ i ∈ Icc u v ∧
          |θ (τ i) - θ u| = (i.val : ℝ) * (2 * Real.pi) ∧
          (‖z (τ i)‖ : ℂ) * Complex.exp ((θ u : ℂ) * Complex.I) = z (τ i) := by
  obtain ⟨θ, hc, ht⟩ := exists_arc_argument huv hz hne
  let V := fun t ↦ (deriv z t / z t).im
  have hv : ContinuousOn V (Icc u v) := Complex.continuous_im.comp_continuousOn
    ((hz.continuous_deriv le_rfl).continuousOn.div hz.continuous.continuousOn hne)
  have hi : IntervalIntegrable V MeasureTheory.volume u v := hv.intervalIntegrable_of_Icc huv
  have hft : (∫ t in u..v, V t) = θ v - θ u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t h ↦ (ht t (by rwa [uIcc_of_le huv] at h)).2) hi
  refine ⟨θ, hc, fun t h ↦ (ht t h).1, ?_, ?_⟩
  · have hsign (x y) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
        (h1 : V x ≤ 0) (h2 : 0 ≤ V y) : False := by
      obtain ⟨t, h, he⟩ := isPreconnected_Icc.intermediate_value hx hy hv
        (show (0 : ℝ) ∈ Icc _ _ from ⟨h1, h2⟩)
      have hh : 0 < |V t| := (hb t h).1.trans_le (hb t h).2
      rw [he, abs_zero] at hh
      exact hh.false
    rw [← hft]
    rcases le_total 0 (V u) with h | h
    · refine le_trans (intervalIntegral.integral_mono_on huv (hB.intervalIntegrable _ _) hi
        (fun t ht ↦ ?_)) (le_abs_self _)
      exact (hb t ht).2.trans_eq (abs_of_pos
        (lt_of_not_ge (fun h' ↦ hsign t u ht (left_mem_Icc.mpr huv) h' h)))
    · refine le_trans ?_ (neg_le_abs _)
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_mono_on huv (hB.intervalIntegrable _ _) hi.neg
      intro t ht
      exact (hb t ht).2.trans_eq (abs_of_neg
        (lt_of_not_ge (hsign u t (left_mem_Icc.mpr huv) ht h)))
  · intro n hn
    have hex (i : Fin (n + 1)) : ∃ t ∈ Icc u v,
        |θ t - θ u| = (i.val : ℝ) * (2 * Real.pi) := by
      apply intermediate_value_Icc huv (hc.sub continuous_const).abs.continuousOn
      exact ⟨by simp; positivity, le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt : (i.val : ℝ) ≤ n) Real.two_pi_pos.le) hn⟩
    choose τ hm he using hex
    refine ⟨τ, fun i j hij ↦ ?_, fun i ↦ ⟨hm i, he i, ?_⟩⟩
    · have h := he i
      rw [hij, he j] at h
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h.symm)
    · have hw : ∃ k : ℤ, θ (τ i) - θ u = k * (2 * Real.pi) := by
        rcases le_total 0 (θ (τ i) - θ u) with h | h
        · exact ⟨i.val, by simpa [abs_of_nonneg h] using he i⟩
        · refine ⟨-(i.val : ℤ), ?_⟩
          rw [Int.cast_neg, Int.cast_natCast, neg_mul]
          simpa only [abs_of_nonpos h, neg_neg] using congrArg Neg.neg (he i)
      obtain ⟨k, hk⟩ := hw
      refine Eq.trans ?_ (ht _ (hm i)).1
      congr 1
      symm
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨k, ?_⟩
      rw [sub_eq_iff_eq_add.mp hk]
      push_cast
      ring

/-- On a spherical arc of length at least `K * s`, small height and tilt
force at least `K / (2π + 1)` revolutions about the projected origin.
For any integer up to this bound we get distinct hits of the initial ray.
Only the arc under consideration must satisfy the projection bounds. -/
public theorem sphericalArc_turns_of_length
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : ℝ → E} {s a b u v K : ℝ}
    (P : E →L[ℝ] ℂ) (N : E →L[ℝ] F)
    (hsplit : ∀ y, ‖P y‖ ^ 2 + ‖N y‖ ^ 2 = ‖y‖ ^ 2)
    (hx : ContDiff ℝ 1 x) (hs : 0 < s) (hr : ∀ t, ‖x t‖ = s)
    (huv : u ≤ v) (hv : ∀ t ∈ Icc u v, deriv x t ≠ 0)
    (ha : ∀ t ∈ Icc u v, ‖N (x t)‖ ≤ a * s)
    (hb : ∀ t ∈ Icc u v, ‖N (deriv x t)‖ ≤ b * ‖deriv x t‖)
    (hsmall : (a ^ 2 + b ^ 2) * (2 * Real.pi + 1) ≤ 1)
    (hK : 0 ≤ K) (hl : K * s ≤ ∫ t in u..v, ‖deriv x t‖) :
    let z := P ∘ x
    (∀ t ∈ Icc u v, z t ≠ 0) ∧
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t ∈ Icc u v, (‖z t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = z t) ∧
      K / (2 * Real.pi + 1) ≤ |θ v - θ u| / (2 * Real.pi) ∧
      ∀ n : ℕ, (n : ℝ) ≤ K / (2 * Real.pi + 1) →
        ∃ τ : Fin (n + 1) → ℝ, Injective τ ∧ ∀ i, τ i ∈ Icc u v ∧
          |θ (τ i) - θ u| = (i.val : ℝ) * (2 * Real.pi) ∧
          (‖z (τ i)‖ : ℂ) * Complex.exp ((θ u : ℂ) * Complex.I) = z (τ i) := by
  intro z
  let d := 1 - (a ^ 2 + b ^ 2)
  have hh : a ^ 2 + b ^ 2 ≤ 1 / 2 := by
    have hp : 2 ≤ 2 * Real.pi + 1 := by linarith [Real.pi_gt_three]
    linarith only [hsmall, mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ a^2 + b^2)]
  have hd : 0 < d := by unfold d; linarith
  have h (t) (ht : t ∈ Icc u v) := sphericalSlice_projection_bounds P N hsplit
    (hx.differentiable one_ne_zero) hs hr hh t (hv t ht) (ha t ht) (hb t ht)
  have hn : ∀ t ∈ Icc u v, z t ≠ 0 := fun t ht ↦ (h t ht).1
  let B := fun t ↦ d / s * ‖deriv x t‖
  have hB : Continuous B := (hx.continuous_deriv le_rfl).norm.const_mul _
  have hb' (t) (ht : t ∈ Icc u v) : 0 < B t ∧ B t ≤ |(deriv z t / z t).im| := by
    refine ⟨mul_pos (div_pos hd hs) (norm_pos_iff.mpr (hv t ht)), ?_⟩
    rw [show B t = _ from (div_mul_eq_mul_div d s ‖deriv x t‖), div_le_iff₀ hs, mul_comm _ s]
    exact (h t ht).2.1
  obtain ⟨θ, hc, hp, hθ, hn'⟩ := exists_arc_turns huv (P.contDiff.comp hx) hn hB hb'
  have hlt : K / (2 * Real.pi + 1) ≤ |θ v - θ u| / (2 * Real.pi) := by
    apply (le_div_iff₀ Real.two_pi_pos).mpr
    unfold B at hθ
    rw [intervalIntegral.integral_const_mul] at hθ
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl (div_pos hd hs).le).trans hθ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * Real.pi + 1),
      show d / s * (K * s) = d * K by
        rw [← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne']]
    dsimp [d]
    linarith only [mul_le_mul_of_nonneg_left hsmall hK]
  exact ⟨hn, θ, hc, hp, hlt, fun n hnl ↦ hn' n ((le_div_iff₀ Real.two_pi_pos).mp
    (hnl.trans hlt))⟩

end LeanGeometry.Ilmanen1995
