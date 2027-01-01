module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular change along a closed spherical slice

Ilmanen (1995), Lemma 12, p. 26: the winding step for an already parametrized
regular closed slice. Work with the projection in oriented orthonormal
coordinates. Neither injectivity nor a choice of traversal sign is required.
Length here counts the parametrized traversal, not the measure of its image.
-/

namespace LeanGeometry.Ilmanen1995

open scoped InnerProductSpace

/-- A global argument of a nonsingular planar trace, recording the signed
integer shift for the specified period (not necessarily the least period). -/
public structure IsSliceArgument (z : ℝ → ℂ) (T : ℝ) (θ : ℝ → ℝ) (k : ℤ) : Prop where
  nonzero : ∀ t, z t ≠ 0
  polar : ∀ t, (‖z t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = z t
  regular : ContDiff ℝ 1 θ
  velocity : ∀ t, deriv θ t = (deriv z t / z t).im
  shift : ∀ t, θ (t + T) - θ t = k * (2 * Real.pi)

/-- Integrating the complex logarithmic derivative gives a global lift,
including for a multiply covered, non-unit projected trace. -/
public theorem exists_isSliceArgument {z : ℝ → ℂ} {T : ℝ}
    (hz : ContDiff ℝ 1 z) (hne : ∀ t, z t ≠ 0) (hp : Function.Periodic z T) :
    ∃ θ k, IsSliceArgument z T θ k := by
  let v := fun t ↦ deriv z t / z t
  have hv : Continuous v := (hz.continuous_deriv le_rfl).div hz.continuous hne
  let F : ℝ → ℂ := fun t ↦ Complex.log (z 0) + ∫ s in (0 : ℝ)..t, v s
  have hF (t : ℝ) : HasDerivAt F (v t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt).const_add _
  have dz (t : ℝ) := (hz.differentiable one_ne_zero t).hasDerivAt
  have hc (t : ℝ) : HasDerivAt (fun s ↦ Complex.exp (F s) / z s) 0 t := by
    have hd := (hF t).cexp.div (dz t) (hne t)
    have he : (Complex.exp (F t) * v t * z t - Complex.exp (F t) * deriv z t) / z t ^ 2 = 0 := by
      rw [mul_assoc, show v t * z t = deriv z t from div_mul_cancel₀ _ (hne t),
        sub_self, zero_div]
    rw [he] at hd
    exact hd
  have hexp (t : ℝ) : Complex.exp (F t) = z t := by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hc s).differentiableAt)
      (fun s ↦ (hc s).deriv) t 0
    have h0 : F 0 = Complex.log (z 0) := by simp [F]
    rw [h0, Complex.exp_log (hne 0), div_self (hne 0)] at h
    exact (div_eq_one_iff_eq (hne t)).mp h
  have hper (t : ℝ) : v (t + T) = v t := by
    have h := (dz (t + T)).comp_add_const t T
    rw [show (fun x ↦ z (x + T)) = z from funext hp] at h
    simp only [v, hp t, h.unique (dz t)]
  have hshift (t : ℝ) : HasDerivAt (fun s ↦ F (s + T) - F s) 0 t := by
    have h := ((hF (t + T)).comp_add_const t T).sub (hF t)
    rw [hper, sub_self] at h
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (F (0 + T)) = Complex.exp (F 0) by rw [hexp, hexp, hp])
  let θ : ℝ → ℝ := fun t ↦ (F t).im
  have hd (t : ℝ) : HasDerivAt θ (v t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hF t)
  refine ⟨θ, k, hne, ?_, ?_, fun t ↦ (hd t).deriv, ?_⟩
  · intro t
    have hn : ‖z t‖ = Real.exp (F t).re := by rw [← Complex.norm_exp, hexp]
    rw [hn, Complex.ofReal_exp, ← Complex.exp_add, show θ t = (F t).im from rfl,
      Complex.re_add_im, hexp]
  · refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (hd t).deriv]
    exact Complex.imCLM.continuous.comp hv
  · intro t
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hshift s).differentiableAt)
      (fun s ↦ (hshift s).deriv) t 0
    rw [hk, add_sub_cancel_left] at h
    simpa [θ] using congrArg Complex.im h

/-- A nonvanishing angular velocity cannot reverse sign. Its absolute integral
is precisely the unsigned integer turn count times `2π`. -/
public theorem IsSliceArgument.turns {z : ℝ → ℂ} {T : ℝ} {θ : ℝ → ℝ} {k : ℤ}
    (h : IsSliceArgument z T θ k) (hT : 0 < T) (hv : ∀ t, deriv θ t ≠ 0) :
    (StrictMono θ ∨ StrictAnti θ) ∧ 0 < k.natAbs ∧
      (∫ t in (0 : ℝ)..T, |deriv θ t|) = k.natAbs * (2 * Real.pi) := by
  have hc := h.regular.continuous_deriv le_rfl
  have hn (a b : ℝ) (ha : deriv θ a ≤ 0) (hb : 0 ≤ deriv θ b) : False := by
    obtain ⟨s, hs⟩ := intermediate_value_univ a b hc (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨ha, hb⟩)
    exact hv s hs
  have hsign : (∀ t, 0 < deriv θ t) ∨ (∀ t, deriv θ t < 0) := by
    rcases lt_or_gt_of_ne (hv 0) with ha | ha
    · exact Or.inr fun t ↦ lt_of_not_ge (hn 0 t ha.le)
    · exact Or.inl fun t ↦ lt_of_not_ge fun ht ↦ hn t 0 ht ha.le
  have hm : StrictMono θ ∨ StrictAnti θ :=
    hsign.imp strictMono_of_deriv_pos strictAnti_of_deriv_neg
  have hdiff : θ T - θ 0 = k * (2 * Real.pi) := by simpa only [zero_add] using h.shift 0
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (h.regular.differentiable one_ne_zero t).hasDerivAt) (hc.intervalIntegrable 0 T)
  refine ⟨hm, Int.natAbs_pos.mpr ?_, ?_⟩
  · rintro rfl
    have heq : θ T = θ 0 := sub_eq_zero.mp (by simpa using hdiff)
    exact hT.ne' ((hm.elim StrictMono.injective StrictAnti.injective) heq)
  · rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos (by positivity : 0 < 2 * Real.pi),
      ← abs_mul, ← hdiff]
    rcases hsign with hpos | hneg
    · simp_rw [fun t ↦ abs_of_pos (hpos t), hi,
        abs_of_pos (sub_pos.mpr (strictMono_of_deriv_pos hpos hT))]
    · simp_rw [fun t ↦ abs_of_neg (hneg t), intervalIntegral.integral_neg, hi,
        abs_of_neg (sub_neg.mpr (strictAnti_of_deriv_neg hneg hT))]

private theorem slice_gram {z v : ℂ} (hz : z ≠ 0) :
    (|(v / z).im| * ‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 2 * ‖v‖ ^ 2 - ⟪z, v⟫_ℝ ^ 2 := by
  have hn : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  rw [mul_pow, sq_abs, Complex.div_im, ← sub_div, Complex.sq_norm, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hn), Complex.sq_norm, Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.normSq_apply]
  ring

private theorem slice_angular_estimate {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {z v : ℂ} {n m : F} {s u a b : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hsmall : a ^ 2 + b ^ 2 ≤ 1 / 2)
    (hx : ‖z‖ ^ 2 + ‖n‖ ^ 2 = s ^ 2) (hv : ‖v‖ ^ 2 + ‖m‖ ^ 2 = u ^ 2)
    (hort : ⟪z, v⟫_ℝ + ⟪n, m⟫_ℝ = 0)
    (ha : ‖n‖ ≤ a * s) (hb : ‖m‖ ≤ b * u) :
    z ≠ 0 ∧ (1 - (a ^ 2 + b ^ 2)) * u ≤ s * |(v / z).im| ∧
      (1 - (a ^ 2 + b ^ 2)) * (s * |(v / z).im|) ≤ u := by
  let d := 1 - (a ^ 2 + b ^ 2)
  have hd : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 := by dsimp [d]; linarith [sq_nonneg a, sq_nonneg b]
  have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow] at ha2 hb2
  have hzlo : d * s ^ 2 ≤ ‖z‖ ^ 2 := by
    dsimp [d]; linarith [mul_nonneg (sq_nonneg b) (sq_nonneg s)]
  have hz : z ≠ 0 := by
    intro h
    have hp := lt_of_lt_of_le (by positivity : 0 < d * s ^ 2) hzlo
    simp [h] at hp
  let J := |(v / z).im| * ‖z‖ ^ 2
  have hJ : 0 ≤ J := by unfold J; positivity
  have hgram : J ^ 2 = (s ^ 2 - ‖n‖ ^ 2) * (u ^ 2 - ‖m‖ ^ 2) - ⟪n, m⟫_ℝ ^ 2 := by
    rw [← hx, ← hv, add_sub_cancel_right, add_sub_cancel_right, ← neg_eq_of_add_eq_zero_right hort,
      neg_sq]
    exact slice_gram hz
  have hlow : d * u * s ≤ J := by
    apply (sq_le_sq₀ (by positivity) hJ).mp
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm n m) 2
    rw [sq_abs, mul_pow] at hcs
    have hd2 : d ^ 2 ≤ d := by nlinarith
    calc
      _ = d ^ 2 * (s ^ 2 * u ^ 2) := by ring
      _ ≤ d * (s ^ 2 * u ^ 2) := mul_le_mul_of_nonneg_right hd2 (by positivity)
      _ ≤ J ^ 2 := by
        rw [hgram]; dsimp [d]
        linarith only [hcs, mul_le_mul_of_nonneg_right ha2 (sq_nonneg u),
          mul_le_mul_of_nonneg_left hb2 (sq_nonneg s)]
  have hzhi : ‖z‖ ^ 2 ≤ s ^ 2 := by linarith [sq_nonneg ‖n‖]
  have hvhi : ‖v‖ ^ 2 ≤ u ^ 2 := by linarith [sq_nonneg ‖m‖]
  have hhigh : J ≤ u * s := by
    apply (sq_le_sq₀ hJ (by positivity)).mp
    rw [mul_comm u, mul_pow s u, show J ^ 2 = _ from slice_gram (v := v) hz]
    exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul hzhi hvhi (sq_nonneg _) (sq_nonneg _))
  refine ⟨hz, le_of_mul_le_mul_right ?_ hs, le_of_mul_le_mul_right ?_ hs⟩
  · calc
      _ ≤ J := hlow
      _ ≤ |(v / z).im| * s ^ 2 := mul_le_mul_of_nonneg_left hzhi (abs_nonneg _)
      _ = _ := by ring
  · calc
      _ = |(v / z).im| * (d * s ^ 2) := by dsimp [d]; ring
      _ ≤ J := mul_le_mul_of_nonneg_left hzlo (abs_nonneg _)
      _ ≤ _ := hhigh

section Slice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x : ℝ → E} {s a b T : ℝ}

/-- Orthogonal splitting into planar and normal coordinates. The two bounds
are on normal height relative to radius and normal velocity relative to speed.
Orthogonality of position and velocity follows from the sphere equation. -/
public theorem sphericalSlice_projection_bounds (P : E →L[ℝ] ℂ) (N : E →L[ℝ] F)
    (hsplit : ∀ y, ‖P y‖ ^ 2 + ‖N y‖ ^ 2 = ‖y‖ ^ 2)
    (hx : Differentiable ℝ x) (hs : 0 < s) (hr : ∀ t, ‖x t‖ = s)
    (hsmall : a ^ 2 + b ^ 2 ≤ 1 / 2) (t : ℝ) (hv : deriv x t ≠ 0)
    (ha : ‖N (x t)‖ ≤ a * s) (hb : ‖N (deriv x t)‖ ≤ b * ‖deriv x t‖) :
    (P ∘ x) t ≠ 0 ∧
    (1 - (a ^ 2 + b ^ 2)) * ‖deriv x t‖ ≤ s * |(deriv (P ∘ x) t / (P ∘ x) t).im| ∧
    (1 - (a ^ 2 + b ^ 2)) * (s * |(deriv (P ∘ x) t / (P ∘ x) t).im|) ≤ ‖deriv x t‖ := by
  have hp := P.hasFDerivAt.comp_hasDerivAt t (hx t).hasDerivAt
  have hn := N.hasFDerivAt.comp_hasDerivAt t (hx t).hasDerivAt
  have hd := hp.norm_sq.add hn.norm_sq
  have heq : (fun y ↦ ‖(P ∘ x) y‖ ^ 2) + (fun y ↦ ‖(N ∘ x) y‖ ^ 2) =
      fun _ ↦ s ^ 2 := by
    funext y; simp only [Pi.add_apply, Function.comp_apply, hsplit, hr]
  rw [heq] at hd
  have hzero := hd.unique (hasDerivAt_const t (s ^ 2))
  rw [hp.deriv]
  exact slice_angular_estimate hs (norm_pos_iff.mpr hv) hsmall
    ((hsplit (x t)).trans (congrArg (· ^ 2) (hr t))) (hsplit (deriv x t))
    (by simp only [Function.comp_apply] at hzero ⊢; linarith) ha hb

/-- A regular spherical traversal with small normal height and tilt has a
strictly monotone projected argument. Its speed integral approximates the
circumference with multiplicity, with quadratic relative error. -/
public theorem exists_sphericalSlice_winding_length (P : E →L[ℝ] ℂ) (N : E →L[ℝ] F)
    (hsplit : ∀ y, ‖P y‖ ^ 2 + ‖N y‖ ^ 2 = ‖y‖ ^ 2)
    (hx : ContDiff ℝ 1 x) (hper : Function.Periodic x T) (hT : 0 < T)
    (hs : 0 < s) (hr : ∀ t, ‖x t‖ = s) (hv : ∀ t, deriv x t ≠ 0)
    (hsmall : a ^ 2 + b ^ 2 ≤ 1 / 2)
    (ha : ∀ t, ‖N (x t)‖ ≤ a * s) (hb : ∀ t, ‖N (deriv x t)‖ ≤ b * ‖deriv x t‖) :
    ∃ θ k, IsSliceArgument (P ∘ x) T θ k ∧ (StrictMono θ ∨ StrictAnti θ) ∧
      0 < k.natAbs ∧ (∫ t in (0 : ℝ)..T, |deriv θ t|) = k.natAbs * (2 * Real.pi) ∧
      (∀ t, (1 - (a ^ 2 + b ^ 2)) * ‖deriv x t‖ ≤ s * |deriv θ t| ∧
        (1 - (a ^ 2 + b ^ 2)) * (s * |deriv θ t|) ≤ ‖deriv x t‖) ∧
      |(∫ t in (0 : ℝ)..T, ‖deriv x t‖) - s * (k.natAbs * (2 * Real.pi))| ≤
        2 * (a ^ 2 + b ^ 2) * (s * (k.natAbs * (2 * Real.pi))) := by
  have hbound (t : ℝ) := sphericalSlice_projection_bounds P N hsplit
    (hx.differentiable one_ne_zero) hs hr hsmall t (hv t) (ha t) (hb t)
  obtain ⟨θ, k, h⟩ := exists_isSliceArgument (T := T) (P.contDiff.comp hx)
    (fun t ↦ (hbound t).1) (fun t ↦ congrArg P (hper t))
  let d := 1 - (a ^ 2 + b ^ 2)
  have hd : 0 < d := by unfold d; linarith
  have hspeed (t : ℝ) : d * ‖deriv x t‖ ≤ s * |deriv θ t| ∧
      d * (s * |deriv θ t|) ≤ ‖deriv x t‖ := by
    rw [h.velocity]; exact (hbound t).2
  have hne (t : ℝ) : deriv θ t ≠ 0 := by
    have hp := lt_of_lt_of_le (mul_pos hd (norm_pos_iff.mpr (hv t))) (hspeed t).1
    intro he; simp [he] at hp
  obtain ⟨hmon, hk, hturn⟩ := h.turns hT hne
  refine ⟨θ, k, h, hmon, hk, hturn, hspeed, ?_⟩
  have hlen := (hx.continuous_deriv le_rfl).norm
  have hang := (h.regular.continuous_deriv le_rfl).abs.const_mul s
  have hl := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le
    ((hang.const_mul d).intervalIntegrable 0 T) (hlen.intervalIntegrable 0 T)
    (fun t _ ↦ (hspeed t).2)
  have hu := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le
    ((hlen.const_mul d).intervalIntegrable 0 T) (hang.intervalIntegrable 0 T)
    (fun t _ ↦ (hspeed t).1)
  simp only [intervalIntegral.integral_const_mul, hturn] at hl hu
  let C := s * (k.natAbs * (2 * Real.pi))
  have hC : 0 ≤ C := by unfold C; positivity
  have hδ : 0 ≤ (a ^ 2 + b ^ 2) * C := mul_nonneg (by positivity) hC
  apply abs_le.mpr
  constructor
  · dsimp [d] at hl; dsimp [C] at hδ; linarith
  · have haux := mul_nonneg hδ (show 0 ≤ 1 - 2 * (a ^ 2 + b ^ 2) by linarith)
    apply le_of_mul_le_mul_left _ hd
    dsimp [C] at haux
    dsimp [d] at hu ⊢
    linarith only [hu, haux]

end Slice

end LeanGeometry.Ilmanen1995
