module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Smooth extension of circle diffeomorphisms to the plane and disks

Given a smooth `2π`-periodic lift `θ̃ : ℝ → ℝ` with `θ̃ (t + 2 * π) = θ̃ t + 2 * π`
and `0 < deriv θ̃ t` everywhere (or an orientation-preserving smooth diffeomorphism
`φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1`), we construct a global `C^∞`
diffeomorphism `H : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ` (and its `ℝ × ℝ` transport) that:
- preserves every Euclidean norm `‖H z‖ = ‖z‖`,
- equals the identity on `closedBall (0 : ℂ) r₁`, and
- equals `r e^{it} ↦ r e^{i θ̃(t)}` on `{z : ℂ | r₂ ≤ ‖z‖}` for any `0 < r₁ < r₂`.

The proof interpolates the angle shift `δ(t) = θ̃ t - t` by a `C^∞` radial
transition `β : ℝ → ℝ` (`0` on `(-∞, r₁]`, `1` on `[r₂, ∞)`, `0 ≤ β ≤ 1`),
checks bijectivity on each circle by strict monotonicity, and proves smoothness
of `H⁻¹` directly via a 5-line injectivity proof for `fderiv ℝ H z` and the
smooth inverse function theorem.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

section PolarHelpers

/-- Local smooth real-angle function around any nonzero complex number `w₀`. -/
private theorem exists_smooth_local_angle {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ θ : ℂ → ℝ,
      ContDiffAt ℝ ∞ θ w₀ ∧
      (∀ᶠ z in 𝓝 w₀, z = (‖z‖ : ℂ) * Complex.exp ((θ z : ℂ) * Complex.I)) ∧
      Complex.exp ((θ w₀ : ℂ) * Complex.I) = w₀ / (‖w₀‖ : ℂ) := by
  let θ₀ : ℝ := Complex.arg w₀
  let θ : ℂ → ℝ := fun z ↦ θ₀ + (Complex.log (w₀⁻¹ * z)).im
  refine ⟨θ, ?_, ?_, ?_⟩
  · have hmem : w₀⁻¹ * w₀ ∈ Complex.slitPlane := by
      rw [inv_mul_cancel₀ hw₀]; exact Complex.one_mem_slitPlane
    have hlog : ContDiffAt ℂ ∞ Complex.log (w₀⁻¹ * w₀) := Complex.contDiffAt_log hmem
    have hmul : ContDiffAt ℂ ∞ (fun z : ℂ ↦ w₀⁻¹ * z) w₀ := contDiffAt_const.mul contDiffAt_id
    have hcomp : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.log (w₀⁻¹ * z)) w₀ :=
      (hlog.comp w₀ hmul).restrict_scalars ℝ
    exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp w₀ hcomp)
  · filter_upwards [(isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hw₀] with z hz
    have hmul_ne : w₀⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero hw₀) hz
    have hpos : 0 < ‖w₀⁻¹ * z‖ := norm_pos_iff.mpr hmul_ne
    have hsplit : Complex.log (w₀⁻¹ * z) =
        (Real.log ‖w₀⁻¹ * z‖ : ℂ) + ((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re]
    have hfactor : (‖w₀⁻¹ * z‖ : ℂ) * Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I) =
        w₀⁻¹ * z := by
      calc (‖w₀⁻¹ * z‖ : ℂ) * Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I)
          = Complex.exp (Real.log ‖w₀⁻¹ * z‖ : ℂ) *
              Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I) := by
              rw [← Complex.ofReal_exp, Real.exp_log hpos]
        _ = Complex.exp (Complex.log (w₀⁻¹ * z)) := by rw [← Complex.exp_add, ← hsplit]
        _ = w₀⁻¹ * z := Complex.exp_log hmul_ne
    have hnorm_mul : ‖w₀‖ * ‖w₀⁻¹ * z‖ = ‖z‖ := by
      rw [norm_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hw₀).ne', one_mul]
    calc z = w₀ * (w₀⁻¹ * z) := by field_simp [hw₀]
      _ = ((‖w₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) *
            ((‖w₀⁻¹ * z‖ : ℂ) * Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I w₀, hfactor]
      _ = ((‖w₀‖ * ‖w₀⁻¹ * z‖ : ℝ) : ℂ) *
            Complex.exp (((θ₀ + (Complex.log (w₀⁻¹ * z)).im : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
      _ = (‖z‖ : ℂ) * Complex.exp ((θ z : ℂ) * Complex.I) := by rw [hnorm_mul]
  · have hθ : θ w₀ = θ₀ := by simp [θ, inv_mul_cancel₀ hw₀]
    rw [hθ]
    have hne : (‖w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀)
    have hpol := Complex.norm_mul_exp_arg_mul_I w₀
    exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact hpol)

/-- Two real angles yielding the same point on the unit circle differ by an
integer multiple of `2 * π`. -/
private theorem eq_add_int_mul_two_pi_of_exp_I_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  have h1 : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    have : (((a - b : ℝ) : ℂ) * Complex.I) = (a : ℂ) * Complex.I - (b : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have him := congrArg Complex.im hk
  simp at him
  exact ⟨k, by linarith⟩

/-- A `2π`-periodic function `g : ℝ → ℝ` descends to a well-defined `C^∞`
function on `ℂ \ {0}` via `z ↦ g (Complex.arg z)`. -/
private theorem contDiffAt_periodic_arg {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : ∀ t : ℝ, g (t + 2 * Real.pi) = g t)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ ↦ g (Complex.arg z)) w₀ := by
  obtain ⟨θ, hθ_sm, hθ_pol, _⟩ := exists_smooth_local_angle hw₀
  have hg_int : ∀ (t : ℝ) (k : ℤ), g (t + (k : ℝ) * (2 * Real.pi)) = g t := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [this, hper]
      exact ih
    | pred n ih =>
      have hsub : ∀ s : ℝ, g (s - 2 * Real.pi) = g s := fun s ↦ by
        have := hper (s - 2 * Real.pi); simpa [sub_add_cancel] using this.symm
      have : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
      rw [this, hsub]
      exact ih
  have heq : (fun z : ℂ ↦ g (Complex.arg z)) =ᶠ[𝓝 w₀] (fun z : ℂ ↦ g (θ z)) := by
    filter_upwards [hθ_pol, (isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hw₀] with z hpol hz
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
        Complex.exp ((θ z : ℂ) * Complex.I) :=
      mul_left_cancel₀ hnorm_ne ((Complex.norm_mul_exp_arg_mul_I z).trans hpol)
    obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_exp_I_eq hexp
    rw [hk, hg_int]
  exact (hg.contDiffAt.comp w₀ hθ_sm).congr_of_eventuallyEq heq

/-- Smoothness of `z ↦ ‖z‖` away from `0` in `ℂ`. -/
private theorem contDiffAt_norm_complex {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) w₀ := by
  have hsq : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2) w₀ :=
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hpos : 0 < w₀.re ^ 2 + w₀.im ^ 2 := by
    have : w₀.re ^ 2 + w₀.im ^ 2 = ‖w₀‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]; exact sq_pos_of_pos (norm_pos_iff.mpr hw₀)
  have hlog : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (z.re ^ 2 + z.im ^ 2)) w₀ :=
    contDiffAt_const.mul (hsq.log hpos.ne')
  have hexp : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Real.exp ((1 / 2 : ℝ) * Real.log (z.re ^ 2 + z.im ^ 2))) w₀ :=
    Real.contDiff_exp.contDiffAt.comp w₀ hlog
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hw₀] with z hz
  have hzpos : 0 < z.re ^ 2 + z.im ^ 2 := by
    have : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnsq, Real.log_pow]; push_cast
  have : (1 / 2 : ℝ) * (2 * Real.log ‖z‖) = Real.log ‖z‖ := by ring
  rw [this, Real.exp_log (norm_pos_iff.mpr hz)]

/-- A smooth map `φ : ℝ → ℝ` satisfying `φ(t + 2π) = φ(t) + 2π` and `0 < deriv φ t`
is strictly increasing and bijective onto `ℝ`. -/
private theorem strictMono_bijective_of_periodic_pos_deriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ t : ℝ, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi)
    (hpos : ∀ t : ℝ, 0 < deriv φ t) :
    StrictMono φ ∧ Bijective φ := by
  have hmono : StrictMono φ :=
    strictMono_of_deriv_pos hpos
  have hper_int : ∀ (t : ℝ) (k : ℤ), φ (t + (k : ℝ) * (2 * Real.pi)) = φ t + (k : ℝ) * (2 * Real.pi) := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hper, ih]; push_cast; ring
    | pred n ih =>
      have hsub : ∀ s : ℝ, φ (s - 2 * Real.pi) = φ s - 2 * Real.pi := fun s ↦ by
        have := hper (s - 2 * Real.pi); rw [sub_add_cancel] at this; linarith
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
      rw [h1, hsub, ih]; push_cast; ring
  refine ⟨hmono, hmono.injective, fun y ↦ ?_⟩
  let k : ℤ := ⌊(y - φ 0) / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_le : (k : ℝ) ≤ (y - φ 0) / (2 * Real.pi) := Int.floor_le _
  have hk_lt : (y - φ 0) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow : φ ((k : ℝ) * (2 * Real.pi)) ≤ y := by
    have := hper_int 0 k; rw [zero_add] at this
    rw [this]; have := (le_div_iff₀ h2pi).mp hk_le; linarith
  have hhigh : y ≤ φ (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    have := hper_int 0 (k + 1); rw [zero_add] at this
    rw [this]; have := (div_lt_iff₀ h2pi).mp hk_lt; push_cast; linarith
  have hle_x : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle_x hφ.continuous.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, hx⟩

/-- A `C^∞` transition function `β : ℝ → ℝ` with `β r = 0` for `r ≤ r₁`,
`β r = 1` for `r ≥ r₂`, and `0 ≤ β r ≤ 1` everywhere. -/
private theorem exists_smooth_radial_transition {r₁ r₂ : ℝ} (h12 : r₁ < r₂) :
    ∃ β : ℝ → ℝ,
      ContDiff ℝ ∞ β ∧
      (∀ r : ℝ, r ≤ r₁ → β r = 0) ∧
      (∀ r : ℝ, r₂ ≤ r → β r = 1) ∧
      (∀ r : ℝ, 0 ≤ β r ∧ β r ≤ 1) := by
  let β : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r - r₁) / (r₂ - r₁))
  have hpos : 0 < r₂ - r₁ := sub_pos.mpr h12
  refine ⟨β,
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun r hr ↦ Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le),
    fun r hr ↦ Real.smoothTransition.one_of_one_le ((one_le_div hpos).mpr (by linarith)),
    fun r ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

end PolarHelpers

section MainExtension

/-- **Global smooth extension of a circle diffeomorphism lift to `ℂ`**.

Given `0 < r₁ < r₂` and a smooth lift `θ̃ : ℝ → ℝ` with `θ̃ (t + 2 * π) = θ̃ t + 2 * π`
and `0 < deriv θ̃ t` everywhere, constructs a global `C^∞` diffeomorphism `H : ℂ ≃ₘ⟮IC, IC⟯ ℂ`
that preserves `‖z‖`, equals the identity on `closedBall 0 r₁`, and equals
`r e^{it} ↦ r e^{i θ̃(t)}` on `{z | r₂ ≤ ‖z‖}`. -/
public theorem exists_smooth_circle_lift_diffeomorph_complex
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {θ_lift : ℝ → ℝ}
    (hθ_smooth : ContDiff ℝ ∞ θ_lift)
    (hθ_per : ∀ t : ℝ, θ_lift (t + 2 * Real.pi) = θ_lift t + 2 * Real.pi)
    (hθ_pos : ∀ t : ℝ, 0 < deriv θ_lift t) :
    ∃ H : Diffeomorph IC IC ℂ ℂ ∞,
      (∀ z : ℂ, ‖H z‖ = ‖z‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₁ → H z = z) ∧
      (∀ r t : ℝ, r₂ ≤ r →
        H ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          (r : ℂ) * Complex.exp ((θ_lift t : ℂ) * Complex.I)) := by
  obtain ⟨β, hβ_sm, hβ_zero, hβ_one, hβ_bd⟩ := exists_smooth_radial_transition h12
  let δ : ℝ → ℝ := fun t ↦ θ_lift t - t
  have hδ_sm : ContDiff ℝ ∞ δ := hθ_smooth.sub contDiff_id
  have hδ_per : ∀ t : ℝ, δ (t + 2 * Real.pi) = δ t := fun t ↦ by
    dsimp [δ]; rw [hθ_per]; ring
  have hδ_int : ∀ (t : ℝ) (k : ℤ), δ (t + (k : ℝ) * (2 * Real.pi)) = δ t := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hδ_per]; exact ih
    | pred n ih =>
      have hsub : ∀ s : ℝ, δ (s - 2 * Real.pi) = δ s := fun s ↦ by
        have := hδ_per (s - 2 * Real.pi); simpa [sub_add_cancel] using this.symm
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
      rw [h1, hsub]; exact ih
  let Hfun : ℂ → ℂ := fun z ↦
    if z = 0 then 0 else z * Complex.exp (((β ‖z‖ * δ (Complex.arg z) : ℝ) : ℂ) * Complex.I)
  have hH_norm : ∀ z : ℂ, ‖Hfun z‖ = ‖z‖ := by
    intro z; dsimp [Hfun]; split_ifs with hz
    · simp [hz]
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hH_id_ball : ∀ z : ℂ, ‖z‖ ≤ r₁ → Hfun z = z := by
    intro z hz; dsimp [Hfun]; split_ifs with h0
    · exact h0.symm
    · rw [hβ_zero ‖z‖ hz, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hH_polar : ∀ (r t : ℝ), 0 < r →
      Hfun ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp (((t + β r * δ t : ℝ) : ℂ) * Complex.I) := by
    intro r t hr
    let z : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
    have hzn : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hzn ▸ hr)
    have hexp_eq : Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rw [hzn] at h1
      exact mul_left_cancel₀ hne h1
    obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_exp_I_eq hexp_eq
    have hδ_eq : δ (Complex.arg z) = δ t := by rw [hk, hδ_int]
    change (if z = 0 then 0 else z * Complex.exp (((β ‖z‖ * δ (Complex.arg z) : ℝ) : ℂ) * Complex.I)) = _
    rw [ite_eq_right hz_ne, hzn, hδ_eq]
    dsimp [z]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hH_outer : ∀ (r t : ℝ), r₂ ≤ r →
      Hfun ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp ((θ_lift t : ℂ) * Complex.I) := by
    intro r t hr
    have hr_pos : 0 < r := (hr₁.trans h12).trans_le hr
    rw [hH_polar r t hr_pos, hβ_one r hr, one_mul]
    congr 2; dsimp [δ]; push_cast; ring
  -- Smoothness of `Hfun` everywhere on `ℂ`.
  have hH_sm : ContDiff ℝ ∞ Hfun := by
    rw [contDiff_iff_contDiffAt]
    intro w₀
    by_cases hw₀ : w₀ = 0
    · subst hw₀
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₁] with z hz
      exact hH_id_ball z (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz))
    · have hnorm_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ β ‖z‖) w₀ :=
        hβ_sm.contDiffAt.comp w₀ (contDiffAt_norm_complex hw₀)
      have harg_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ δ (Complex.arg z)) w₀ :=
        contDiffAt_periodic_arg hδ_sm hδ_per hw₀
      have hphase : ContDiffAt ℝ ∞
          (fun z : ℂ ↦ Complex.exp (((β ‖z‖ * δ (Complex.arg z) : ℝ) : ℂ) * Complex.I)) w₀ := by
        have hre : ContDiffAt ℝ ∞ (fun z : ℂ ↦ β ‖z‖ * δ (Complex.arg z)) w₀ := hnorm_sm.mul harg_sm
        have hc : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (((β ‖z‖ * δ (Complex.arg z) : ℝ) : ℂ) * Complex.I)) w₀ :=
          (Complex.ofRealCLM.contDiff.contDiffAt.comp w₀ hre).mul contDiffAt_const
        exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt.comp w₀ hc
      refine (contDiffAt_id.mul hphase).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hw₀] with z hz
      simp [Hfun]
  -- Bijectivity of `Hfun` via slicewise strict monotonicity.
  let φ_r (r : ℝ) : ℝ → ℝ := fun t ↦ (1 - β r) * t + β r * θ_lift t
  have hφr_eq : ∀ r t : ℝ, φ_r r t = t + β r * δ t := fun r t ↦ by dsimp [φ_r, δ]; ring
  have hφr_bij : ∀ r : ℝ, StrictMono (φ_r r) ∧ Bijective (φ_r r) := fun r ↦ by
    refine strictMono_bijective_of_periodic_pos_deriv
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hθ_smooth))
      (fun t ↦ by dsimp [φ_r]; rw [hθ_per]; ring)
      (fun t ↦ ?_)
    have hd : HasDerivAt (φ_r r) ((1 - β r) + β r * deriv θ_lift t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - β r) * s) (1 - β r) t := by
        simpa using (hasDerivAt_id t).const_mul (1 - β r)
      have h2 : HasDerivAt (fun s : ℝ ↦ β r * θ_lift s) (β r * deriv θ_lift t) t :=
        ((hθ_smooth.differentiable (by simp)) t).hasDerivAt.const_mul (β r)
      exact h1.add h2
    rw [hd.deriv]
    have ⟨h0, h1⟩ := hβ_bd r
    have hdt := hθ_pos t
    have hprod_nn : 0 ≤ β r * deriv θ_lift t := mul_nonneg h0 hdt.le
    rcases eq_or_lt_of_le h0 with hz0 | hpos0
    · rw [← hz0]; norm_num
    · linarith [mul_pos hpos0 hdt]
  have hH_bij : Bijective Hfun := by
    constructor
    · intro z₁ z₂ heq
      have hn : ‖z₁‖ = ‖z₂‖ := by rw [← hH_norm z₁, ← hH_norm z₂, heq]
      by_cases h0 : ‖z₁‖ = 0
      · have hz₁ : z₁ = 0 := norm_eq_zero.mp h0
        have hz₂ : z₂ = 0 := norm_eq_zero.mp (hn ▸ h0)
        exact hz₁.trans hz₂.symm
      · let r := ‖z₁‖
        have hr : 0 < r := lt_of_le_of_ne (norm_nonneg z₁) (Ne.symm h0)
        let t₁ := Complex.arg z₁
        let t₂ := Complex.arg z₂
        have hz₁ : z₁ = (r : ℂ) * Complex.exp ((t₁ : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z₁).symm
        have hz₂ : z₂ = (r : ℂ) * Complex.exp ((t₂ : ℂ) * Complex.I) := by
          have := (Complex.norm_mul_exp_arg_mul_I z₂).symm; rwa [← hn] at this
        rw [hz₁, hz₂, hH_polar r t₁ hr, hH_polar r t₂ hr, ← hφr_eq, ← hφr_eq] at heq
        have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') heq
        obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_exp_I_eq hexp
        have hper_k : φ_r r (t₂ + (k : ℝ) * (2 * Real.pi)) = φ_r r t₂ + (k : ℝ) * (2 * Real.pi) := by
          dsimp [φ_r]
          have hθk : θ_lift (t₂ + (k : ℝ) * (2 * Real.pi)) = θ_lift t₂ + (k : ℝ) * (2 * Real.pi) := by
            have := hδ_int t₂ k; dsimp [δ] at this; linarith
          rw [hθk]; ring
        have ht_eq : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := (hφr_bij r).2.1 (hk.trans hper_k.symm)
        rw [hz₁, hz₂, ht_eq]
        congr 1
        have : (((t₂ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
            (t₂ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro w
      by_cases hw : w = 0
      · exact ⟨0, by simp [Hfun, hw]⟩
      · let r := ‖w‖
        have hr : 0 < r := norm_pos_iff.mpr hw
        obtain ⟨t, ht⟩ := (hφr_bij r).2.2 (Complex.arg w)
        refine ⟨(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I), ?_⟩
        rw [hH_polar r t hr, ← hφr_eq, ht, Complex.norm_mul_exp_arg_mul_I]
  -- Invertibility of `fderiv ℝ Hfun z` everywhere on `ℂ`.
  have hH_fd_inj : ∀ z : ℂ, Injective (fderiv ℝ Hfun z) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have heq : Hfun =ᶠ[𝓝 (0 : ℂ)] id := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₁] with w hw
        exact hH_id_ball w (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw))
      rw [heq.fderiv_eq]
      change Injective (fderiv ℝ (fun w : ℂ ↦ w) 0)
      rw [fderiv_fun_id]
      exact injective_id
    · let r := ‖z‖
      have hr : 0 < r := norm_pos_iff.mpr hz
      let L := fderiv ℝ Hfun z
      have hLd : HasFDerivAt Hfun L z := (hH_sm.differentiable (by simp) z).hasFDerivAt
      -- Differentiate `‖Hfun w‖² = ‖w‖²` at `z` in direction `v`.
      have hnorm_orth : ∀ v : ℂ, L v = 0 → ⟪z, v⟫_ℝ = 0 := by
        intro v hv
        have hray : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have hcomp : HasDerivAt (fun s : ℝ ↦ Hfun (z + s • v)) (L v) 0 := by
          have hLd0 : HasFDerivAt Hfun L (z + (0 : ℝ) • v) := by simpa using hLd
          exact hLd0.comp_hasDerivAt 0 hray
        have h1 : HasDerivAt (fun s : ℝ ↦ ‖Hfun (z + s • v)‖ ^ 2) (2 * ⟪Hfun z, L v⟫_ℝ) 0 := by
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
          have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
          have hns := (hre.pow 2).add (him.pow 2)
          have hfn : (fun s : ℝ ↦ ‖Hfun (z + s • v)‖ ^ 2) =
              ((Complex.reCLM ∘ fun s ↦ Hfun (z + s • v)) ^ 2 +
               (Complex.imCLM ∘ fun s ↦ Hfun (z + s • v)) ^ 2) := by
            ext s
            simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply,
              Complex.reCLM_apply, Complex.imCLM_apply]
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [hfn]
          convert hns using 1
          simp [Complex.inner, Complex.mul_re]; ring
        have h2 : HasDerivAt (fun s : ℝ ↦ ‖z + s • v‖ ^ 2) (2 * ⟪z, v⟫_ℝ) 0 := by
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hray
          have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hray
          have hns := (hre.pow 2).add (him.pow 2)
          have hfn : (fun s : ℝ ↦ ‖z + s • v‖ ^ 2) =
              ((Complex.reCLM ∘ fun s ↦ z + s • v) ^ 2 +
               (Complex.imCLM ∘ fun s ↦ z + s • v) ^ 2) := by
            ext s
            simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply,
              Complex.reCLM_apply, Complex.imCLM_apply]
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [hfn]
          convert hns using 1
          simp [Complex.inner, Complex.mul_re]; ring
        have hsame : (fun s : ℝ ↦ ‖Hfun (z + s • v)‖ ^ 2) = fun s : ℝ ↦ ‖z + s • v‖ ^ 2 := by
          ext s; rw [hH_norm]
        rw [hsame] at h1
        have heq := h1.unique h2
        rw [hv, inner_zero_right, mul_zero] at heq
        linarith
      -- Differentiate `s ↦ Hfun (z * exp (I * s))` at `s = 0`.
      let t₀ := Complex.arg z
      let dφ : ℝ := (1 - β r) + β r * deriv θ_lift t₀
      have hdφ_pos : 0 < dφ := by
        have ⟨h0, h1⟩ := hβ_bd r
        have hdt := hθ_pos t₀
        dsimp [dφ]
        rcases eq_or_lt_of_le h0 with hz0 | hpos0
        · rw [← hz0]; norm_num
        · linarith [mul_pos hpos0 hdt]
      have htang : L (Complex.I * z) = ((dφ : ℂ) * Complex.I) * Hfun z := by
        have hz_pol : z = (r : ℂ) * Complex.exp ((t₀ : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        have hcurve : HasDerivAt (fun s : ℝ ↦ z * Complex.exp ((s : ℂ) * Complex.I))
            (Complex.I * z) 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
            simpa using this
          have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) Complex.I 0 := by
            have h := (Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * Complex.I)).scomp 0 h1
            dsimp [Function.comp_def] at h
            simpa using h
          have h3 := h2.const_mul z
          convert h3 using 1
          ring
        have hcompL : HasDerivAt (fun s : ℝ ↦ Hfun (z * Complex.exp ((s : ℂ) * Complex.I)))
            (L (Complex.I * z)) 0 := by
          have hLd0 : HasFDerivAt Hfun L (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
            simpa using hLd
          exact hLd0.comp_hasDerivAt 0 hcurve
        have hform : (fun s : ℝ ↦ Hfun (z * Complex.exp ((s : ℂ) * Complex.I))) =
            fun s : ℝ ↦ (r : ℂ) * Complex.exp (((φ_r r (t₀ + s) : ℝ) : ℂ) * Complex.I) := by
          ext s
          have heq : z * Complex.exp ((s : ℂ) * Complex.I) =
              (r : ℂ) * Complex.exp (((t₀ + s : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [hz_pol]
            rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [heq, hH_polar r (t₀ + s) hr, ← hφr_eq]
        have hφ_d : HasDerivAt (fun s : ℝ ↦ φ_r r (t₀ + s)) dφ 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (1 - β r) * (t₀ + s)) (1 - β r) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add t₀).const_mul (1 - β r)
          have h2 : HasDerivAt (fun s : ℝ ↦ β r * θ_lift (t₀ + s)) (β r * deriv θ_lift t₀) 0 := by
            have ht := ((hθ_smooth.differentiable (by simp)) (t₀ + 0)).hasDerivAt.comp 0
              ((hasDerivAt_id (0 : ℝ)).const_add t₀)
            simpa using ht.const_mul (β r)
          exact h1.add h2
        have hcompR : HasDerivAt
            (fun s : ℝ ↦ (r : ℂ) * Complex.exp (((φ_r r (t₀ + s) : ℝ) : ℂ) * Complex.I))
            (((dφ : ℂ) * Complex.I) * Hfun z) 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ ((φ_r r (t₀ + s) : ℝ) : ℂ) * Complex.I)
              ((dφ : ℂ) * Complex.I) 0 :=
            (hφ_d.ofReal_comp).mul_const Complex.I
          have h2 := (Complex.hasDerivAt_exp (((φ_r r (t₀ + 0) : ℝ) : ℂ) * Complex.I)).scomp 0 h1
          have h3 := h2.const_mul (r : ℂ)
          dsimp [Function.comp_def] at h3
          have hHz : Hfun z = (r : ℂ) * Complex.exp (((φ_r r t₀ : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [hz_pol]
            rw [hH_polar r t₀ hr, ← hφr_eq]
          rw [add_zero] at h3
          convert h3 using 1
          rw [hHz]; ring
        rw [hform] at hcompL
        exact hcompL.unique hcompR
      intro v₁ v₂ hv
      have hLv : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      have horth := hnorm_orth (v₁ - v₂) hLv
      have hinner_eq : (v₁.re - v₂.re) * z.re + (v₁.im - v₂.im) * z.im = 0 := by
        simpa [Complex.inner, Complex.mul_re, Complex.sub_re, Complex.sub_im, mul_comm] using horth
      let c : ℝ := ((v₁ - v₂).im * z.re - (v₁ - v₂).re * z.im) / (z.re ^ 2 + z.im ^ 2)
      have hzsq_ne : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
        have : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [this]; exact (sq_pos_of_pos hr).ne'
      have hvec : v₁ - v₂ = c • (Complex.I * z) := by
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, mul_neg, sub_zero]
          dsimp [c]; field_simp [hzsq_ne]; linear_combination z.re * hinner_eq
        · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, add_zero]
          dsimp [c]; field_simp [hzsq_ne]; linear_combination z.im * hinner_eq
      rw [hvec, map_smul, htang] at hLv
      have hHz_ne : Hfun z ≠ 0 := norm_pos_iff.mp (hH_norm z ▸ hr)
      have hdφ_ne : ((dφ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hdφ_pos.ne') Complex.I_ne_zero
      have hmul_eq : (c : ℂ) * (((dφ : ℂ) * Complex.I) * Hfun z) = 0 := by
        simpa [Complex.real_smul] using hLv
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp hmul_eq with hc | hrest
        · exact Complex.ofReal_eq_zero.mp hc
        · exact absurd hrest (mul_ne_zero hdφ_ne hHz_ne)
      rw [hc0, zero_smul] at hvec
      exact sub_eq_zero.mp hvec
  -- Assemble global `Diffeomorph IC IC ℂ ℂ ∞` using the smooth inverse function theorem.
  let e : ℂ ≃ ℂ := Equiv.ofBijective Hfun hH_bij
  have hsymm_sm : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    let z := e.symm w
    have hHz : Hfun z = w := e.apply_symm_apply w
    let L := fderiv ℝ Hfun z
    have hL_bij : Bijective L.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (hH_fd_inj z) |> fun h ↦ ⟨hH_fd_inj z, h⟩
    let L_eq : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
    have hLd_z : HasFDerivAt Hfun L z := (hH_sm.differentiable (by simp) z).hasFDerivAt
    have hStrict_raw : HasStrictFDerivAt Hfun L z :=
      (hH_sm.contDiffAt (x := z)).hasStrictFDerivAt hLd_z (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hStrict : HasStrictFDerivAt Hfun (L_eq : ℂ →L[ℝ] ℂ) z := hStrict_raw
    have hloc_inv : ContDiffAt ℝ ∞ (hStrict.localInverse Hfun L_eq z) w := by
      rw [← hHz]
      exact (hH_sm.contDiffAt (x := z)).to_localInverse (n := ∞) hStrict.hasFDerivAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hev : (e.symm : ℂ → ℂ) =ᶠ[𝓝 w] hStrict.localInverse Hfun L_eq z := by
      have hopen : ∀ᶠ y in 𝓝 w, Hfun (hStrict.localInverse Hfun L_eq z y) = y := by
        rw [← hHz]; exact hStrict.eventually_right_inverse
      exact hopen.mono fun y hy ↦ (e.symm_apply_eq.mpr hy.symm)
    exact hloc_inv.congr_of_eventuallyEq hev
  let H : Diffeomorph IC IC ℂ ℂ ∞ :=
    { toEquiv := e
      contMDiff_toFun := hH_sm.contMDiff
      contMDiff_invFun := hsymm_sm.contMDiff }
  exact ⟨H, hH_norm, hH_id_ball, hH_outer⟩

/-- Restriction of a norm-preserving diffeomorphism `H : ℂ ≃ₘ⟮IC, IC⟯ ℂ` to an
open disk `Metric.ball (0 : ℂ) R`. -/
public noncomputable def restrictDiffeomorphBall
    (H : Diffeomorph IC IC ℂ ℂ ∞)
    (hnorm : ∀ z : ℂ, ‖H z‖ = ‖z‖) (R : ℝ) :
    letI : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) R) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) R, Metric.isOpen_ball⟩)
    Diffeomorph IC IC ↥(Metric.ball (0 : ℂ) R) ↥(Metric.ball (0 : ℂ) R) ∞ :=
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) R, Metric.isOpen_ball⟩
  letI : ChartedSpace ℂ ↥U := TopologicalSpace.Opens.instChartedSpace (s := U)
  let hmk : ∀ (f : ℂ → ℂ) (hf_mem : ∀ z : ℂ, z ∈ U → f z ∈ U),
      ContMDiff IC IC ∞ f → ContMDiff IC IC ∞ (fun z : ↥U ↦ (⟨f z.val, hf_mem z.val z.2⟩ : ↥U)) :=
    fun f hf_mem hf x ↦ by
      rw [contMDiffAt_iff]
      refine ⟨(hf.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousAt, ?_⟩
      have hfx : ContDiffAt ℝ ∞ f x.val := (contMDiffAt_iff_contDiffAt.mp (hf x.val))
      have hch : ∀ (a b : ↥U), (chartAt ℂ a) b = b.val := fun _ _ ↦ rfl
      have hcs : ∀ (a : ↥U) (y : ℂ), y ∈ (chartAt ℂ a).target → ((chartAt ℂ a).symm y).val = y :=
        fun a y hy ↦ (chartAt ℂ a).right_inv hy
      have hx_tgt : x.val ∈ (chartAt ℂ x).target := by
        have : (chartAt ℂ x) x ∈ (chartAt ℂ x).target :=
          (chartAt ℂ x).map_source (mem_chart_source ℂ x)
        rwa [hch] at this
      have htgt_nhds : (chartAt ℂ x).target ∈ 𝓝 x.val :=
        (chartAt ℂ x).open_target.mem_nhds hx_tgt
      refine (hfx.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds htgt_nhds] with y hy
        simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
        change (chartAt ℂ (⟨f x.val, hf_mem x.val x.2⟩ : ↥U))
          ⟨f ((chartAt ℂ x).symm y).val, _⟩ = f y
        rw [hch]
        exact congrArg f (hcs x y hy)
      · simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
        change (chartAt ℂ (⟨f x.val, hf_mem x.val x.2⟩ : ↥U))
          ⟨f ((chartAt ℂ x).symm x.val).val, _⟩ = f x.val
        rw [hch]
        exact congrArg f (hcs x x.val hx_tgt)
  { toFun := fun z ↦ ⟨H z.val, by
      show dist (H z.val) 0 < R
      rw [dist_zero_right, hnorm, ← dist_zero_right]
      exact z.2⟩
    invFun := fun z ↦ ⟨H.symm z.val, by
      show dist (H.symm z.val) 0 < R
      have := hnorm (H.symm z.val)
      rw [H.apply_symm_apply] at this
      rw [dist_zero_right, ← this, ← dist_zero_right]
      exact z.2⟩
    left_inv := fun z ↦ Subtype.ext (H.symm_apply_apply z.val)
    right_inv := fun z ↦ Subtype.ext (H.apply_symm_apply z.val)
    contMDiff_toFun := hmk H (fun z hz ↦ by
      show dist (H z) 0 < R; rw [dist_zero_right, hnorm, ← dist_zero_right]; exact hz) H.contMDiff
    contMDiff_invFun := hmk H.symm (fun z hz ↦ by
      show dist (H.symm z) 0 < R
      have := hnorm (H.symm z); rw [H.apply_symm_apply] at this
      rw [dist_zero_right, ← this, ← dist_zero_right]; exact hz) H.symm.contMDiff }

/-- Extract a smooth `2π`-periodic lift `θ̃ : ℝ → ℝ` with `θ̃ (t + 2π) = θ̃ t + 2π`
and `0 < deriv θ̃ t` from a smooth orientation-preserving circle map
`φ : ℂ → ℂ` (after checking the winding sign via `ω(t) = (γ(t)⁻¹ * γ'(t)).im`). -/
public theorem exists_smooth_lift_of_circle_map
    {φ : ℂ → ℂ}
    (hφ_sm : ∀ z : ℂ, ‖z‖ = 1 → ContDiffAt ℝ ∞ φ z)
    (hφ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1)
    (hφ_inj : InjOn φ (Metric.sphere (0 : ℂ) 1))
    (hφ_diff_inj : ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ φ z (Complex.I * z) ≠ 0) :
    ∃ (rev : Bool) (θ_lift : ℝ → ℝ),
      ContDiff ℝ ∞ θ_lift ∧
      (∀ t : ℝ, θ_lift (t + 2 * Real.pi) = θ_lift t + 2 * Real.pi) ∧
      (∀ t : ℝ, 0 < deriv θ_lift t) ∧
      (∀ t : ℝ, Complex.exp ((θ_lift t : ℂ) * Complex.I) =
        if rev then starRingEnd ℂ (φ (Complex.exp ((t : ℂ) * Complex.I)))
        else φ (Complex.exp ((t : ℂ) * Complex.I))) := by
  let γ : ℝ → ℂ := fun t ↦ φ (Complex.exp ((t : ℂ) * Complex.I))
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦
    hφ_norm _ (Complex.norm_exp_ofReal_mul_I t)
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t ↦ norm_pos_iff.mp (hγ_norm t ▸ one_pos)
  have hγ_sm : ContDiff ℝ ∞ γ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have he : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) t :=
      (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt
    exact (hφ_sm _ (Complex.norm_exp_ofReal_mul_I t)).comp t he
  have hγ_per : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := fun t ↦ by
    dsimp [γ]
    have : (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let angVel : ℝ → ℝ := fun t ↦ ((γ t)⁻¹ * deriv γ t).im
  have hangVel_sm : ContDiff ℝ ∞ angVel := by
    have hinv : ContDiff ℝ ∞ (fun t ↦ (γ t)⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun t ↦
        ((contDiffAt_inv (𝕜 := ℂ) (hγ_ne t)).restrict_scalars ℝ).comp t hγ_sm.contDiffAt
    have hder : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ_sm).2
    exact Complex.imCLM.contDiff.comp (hinv.mul hder)
  have hγ_deriv_eq : ∀ t : ℝ, deriv γ t = (angVel t : ℂ) * Complex.I * γ t := by
    intro t
    have hgd : HasDerivAt γ (deriv γ t) t := (hγ_sm.differentiable (by simp) t).hasDerivAt
    have hnsq : HasDerivAt (fun s : ℝ ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, deriv γ t⟫_ℝ) t := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hgd
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hgd
      have hns := (hre.pow 2).add (him.pow 2)
      have hfn : (fun s : ℝ ↦ ‖γ s‖ ^ 2) =
          ((Complex.reCLM ∘ γ) ^ 2 + (Complex.imCLM ∘ γ) ^ 2) := by
        ext s
        simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply,
          Complex.reCLM_apply, Complex.imCLM_apply]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hfn]
      convert hns using 1
      simp [Complex.inner, Complex.mul_re]; ring
    have hconst : HasDerivAt (fun s : ℝ ↦ ‖γ s‖ ^ 2) 0 t := by
      have : (fun s : ℝ ↦ ‖γ s‖ ^ 2) = fun _ ↦ (1 : ℝ) := by ext s; simp [hγ_norm s]
      rw [this]; exact hasDerivAt_const t 1
    have hre0 : ((γ t)⁻¹ * deriv γ t).re = 0 := by
      have h0 : ⟪γ t, deriv γ t⟫_ℝ = 0 := by linarith [hnsq.unique hconst]
      have hnormsq : Complex.normSq (γ t) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hγ_norm t]; norm_num
      have hinv : (γ t)⁻¹ = starRingEnd ℂ (γ t) := by
        rw [Complex.inv_def, hnormsq]; simp
      rw [hinv]
      have : (starRingEnd ℂ (γ t) * deriv γ t).re = ⟪γ t, deriv γ t⟫_ℝ := by
        simp [Complex.inner, Complex.mul_re, mul_comm]
      rw [this, h0]
    have hsplit : (γ t)⁻¹ * deriv γ t = (angVel t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [angVel, hre0]
    calc deriv γ t = γ t * ((γ t)⁻¹ * deriv γ t) := by field_simp [hγ_ne t]
      _ = γ t * ((angVel t : ℂ) * Complex.I) := by rw [hsplit]
      _ = (angVel t : ℂ) * Complex.I * γ t := by ring
  have hangVel_ne : ∀ t : ℝ, angVel t ≠ 0 := by
    intro t h0
    have hd0 : deriv γ t = 0 := by rw [hγ_deriv_eq t, h0]; simp
    have hcomp : HasDerivAt γ (fderiv ℝ φ (Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
          simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
        have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).scomp t hlin
        dsimp [Function.comp_def] at h2
        simpa [mul_comm] using h2
      have hfd := ((hφ_sm _ (Complex.norm_exp_ofReal_mul_I t)).differentiableAt (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt t h1
    rw [hcomp.deriv] at hd0
    exact hφ_diff_inj _ (Complex.norm_exp_ofReal_mul_I t) hd0
  -- By IVT, `angVel` has constant strict sign everywhere on `ℝ`.
  have hsign : (∀ t : ℝ, 0 < angVel t) ∨ (∀ t : ℝ, angVel t < 0) := by
    rcases lt_or_gt_of_ne (hangVel_ne 0) with hneg | hpos
    · right; intro t
      by_contra! hge
      have hgt : 0 < angVel t := lt_of_le_of_ne hge (hangVel_ne t).symm
      rcases le_total 0 t with ht | ht
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hangVel_sm.continuous.continuousOn ⟨hneg.le, hgt.le⟩
        exact hangVel_ne s hs
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht hangVel_sm.continuous.continuousOn ⟨hneg.le, hgt.le⟩
        exact hangVel_ne s hs
    · left; intro t
      by_contra! hle
      have hlt : angVel t < 0 := lt_of_le_of_ne hle (hangVel_ne t)
      rcases le_total 0 t with ht | ht
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht hangVel_sm.continuous.continuousOn ⟨hlt.le, hpos.le⟩
        exact hangVel_ne s hs
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hangVel_sm.continuous.continuousOn ⟨hlt.le, hpos.le⟩
        exact hangVel_ne s hs
  let θ₀ : ℝ → ℝ := fun t ↦ Complex.arg (γ 0) + ∫ s in (0 : ℝ)..t, angVel s
  have hθ₀_deriv : ∀ t : ℝ, HasDerivAt θ₀ (angVel t) t := fun t ↦ by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hangVel_sm.continuous.intervalIntegrable 0 t)
      (hangVel_sm.continuous.stronglyMeasurableAtFilter _ _)
      hangVel_sm.continuous.continuousAt
    exact hftc.const_add _
  have hθ₀_sm : ContDiff ℝ ∞ θ₀ := by
    have h1 : ContDiff ℝ 1 θ₀ := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hθ₀_deriv t).differentiableAt,
       by simpa [funext fun t ↦ (hθ₀_deriv t).deriv] using hangVel_sm.continuous⟩
    refine (contDiff_infty_iff_deriv.mpr ⟨h1.differentiable (by norm_num), ?_⟩)
    simpa [funext fun t ↦ (hθ₀_deriv t).deriv] using hangVel_sm
  have hγ_eq_exp : ∀ t : ℝ, γ t = Complex.exp ((θ₀ t : ℂ) * Complex.I) := by
    let g : ℝ → ℂ := fun t ↦ γ t * Complex.exp (-((θ₀ t : ℂ) * Complex.I))
    have hg_d : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have h1 : HasDerivAt γ ((angVel t : ℂ) * Complex.I * γ t) t := by
        rw [← hγ_deriv_eq t]; exact (hγ_sm.differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ -((θ₀ s : ℂ) * Complex.I)) (-((angVel t : ℂ) * Complex.I)) t :=
        ((hθ₀_deriv t).ofReal_comp.mul_const Complex.I).neg
      have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((θ₀ s : ℂ) * Complex.I)))
          ((-((angVel t : ℂ) * Complex.I)) * Complex.exp (-((θ₀ t : ℂ) * Complex.I))) t := by
        have h := (Complex.hasDerivAt_exp (-((θ₀ t : ℂ) * Complex.I))).scomp t h2
        dsimp [Function.comp_def] at h
        exact h
      have hmul : HasDerivAt (fun s : ℝ ↦ γ s * Complex.exp (-((θ₀ s : ℂ) * Complex.I)))
          (((angVel t : ℂ) * Complex.I * γ t) * Complex.exp (-((θ₀ t : ℂ) * Complex.I)) +
           γ t * ((-((angVel t : ℂ) * Complex.I)) * Complex.exp (-((θ₀ t : ℂ) * Complex.I)))) t :=
        h1.mul h3
      have hzero : ((angVel t : ℂ) * Complex.I * γ t) * Complex.exp (-((θ₀ t : ℂ) * Complex.I)) +
          γ t * ((-((angVel t : ℂ) * Complex.I)) * Complex.exp (-((θ₀ t : ℂ) * Complex.I))) = 0 := by
        ring
      rw [hzero] at hmul
      exact hmul
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hg_d s).differentiableAt)
        (fun s ↦ (hg_d s).deriv) t 0
    have hg0 : g 0 = 1 := by
      dsimp [g, θ₀]
      rw [intervalIntegral.integral_same, add_zero, Complex.exp_neg]
      have hpol := Complex.norm_mul_exp_arg_mul_I (γ 0)
      rw [hγ_norm 0, Complex.ofReal_one, one_mul] at hpol
      exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mpr hpol.symm
    intro t
    have ht := (hg_const t).trans hg0
    dsimp [g] at ht
    rw [Complex.exp_neg] at ht
    exact eq_of_mul_inv_eq_one ht
  have hangVel_per : ∀ t : ℝ, angVel (t + 2 * Real.pi) = angVel t := fun t ↦ by
    dsimp [angVel]
    have hd : deriv γ (t + 2 * Real.pi) = deriv γ t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ γ (s + 2 * Real.pi)) (deriv γ (t + 2 * Real.pi)) t :=
        ((hγ_sm.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt).comp_add_const t (2 * Real.pi)
      have heq : (fun s : ℝ ↦ γ (s + 2 * Real.pi)) = γ := funext hγ_per
      rw [heq] at h1
      exact h1.unique (hγ_sm.differentiable (by simp) t).hasDerivAt
    rw [hγ_per t, hd]
  have hdiff_per : ∀ t : ℝ, θ₀ (t + 2 * Real.pi) - θ₀ t = θ₀ (2 * Real.pi) - θ₀ 0 := fun t ↦ by
    let ψ : ℝ → ℝ := fun u ↦ θ₀ (u + 2 * Real.pi) - θ₀ u
    have hψ_d : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ θ₀ (u + 2 * Real.pi)) (angVel (s + 2 * Real.pi)) s :=
        (hθ₀_deriv (s + 2 * Real.pi)).comp_add_const s (2 * Real.pi)
      have hsub : HasDerivAt (fun u : ℝ ↦ θ₀ (u + 2 * Real.pi) - θ₀ u)
          (angVel (s + 2 * Real.pi) - angVel s) s :=
        h1.sub (hθ₀_deriv s)
      rwa [hangVel_per s, sub_self] at hsub
    have hconst : ψ t = ψ 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hψ_d s).differentiableAt)
        (fun s ↦ (hψ_d s).deriv) t 0
    simpa [ψ] using hconst
  have hγ_2pi : Complex.exp ((θ₀ (2 * Real.pi) : ℂ) * Complex.I) =
      Complex.exp ((θ₀ 0 : ℂ) * Complex.I) := by
    rw [← hγ_eq_exp (2 * Real.pi), ← hγ_eq_exp 0]
    simpa using hγ_per 0
  obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_exp_I_eq hγ_2pi
  rcases hsign with hpos | hneg
  · have hmono : StrictMono θ₀ := strictMono_of_deriv_pos fun t ↦ by rw [(hθ₀_deriv t).deriv]; exact hpos t
    have hgt0 : 0 < θ₀ (2 * Real.pi) - θ₀ 0 := sub_pos.mpr (hmono (by positivity))
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith
      have : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left this (by positivity)
      exact_mod_cast this
    have hk_eq : k = 1 := by
      by_contra hne
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have hmem : θ₀ 0 + 2 * Real.pi ∈ Icc (θ₀ 0) (θ₀ (2 * Real.pi)) := by
        constructor <;> nlinarith [Real.pi_pos]
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        hθ₀_sm.continuous.continuousOn hmem
      have hs_lt : s < 2 * Real.pi := lt_of_le_of_ne hs.2 fun heq ↦ by
        rw [heq] at hθs; nlinarith [Real.pi_pos]
      have hγ_eq : γ s = γ 0 := by
        rw [hγ_eq_exp s, hγ_eq_exp 0, hθs]
        have : (((θ₀ 0 + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            (θ₀ 0 : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hexp_eq := hφ_inj (by simp [Complex.norm_exp_ofReal_mul_I]) (by simp) hγ_eq
      obtain ⟨m, hm⟩ := eq_add_int_mul_two_pi_of_exp_I_eq hexp_eq
      have hms : s = (m : ℝ) * (2 * Real.pi) := by linarith
      have hm0 : 0 ≤ m := by
        have : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) := by linarith [hs.1]
        have : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left this (by positivity)
        exact_mod_cast this
      have hm1 : m < 1 := by
        have : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
        have : (m : ℝ) < 1 := lt_of_mul_lt_mul_right this (by positivity)
        exact_mod_cast this
      have : m = 0 := by omega
      subst this; simp at hms; subst hms
      linarith [Real.pi_pos]
    refine ⟨false, θ₀, hθ₀_sm, fun t ↦ ?_, fun t ↦ by rw [(hθ₀_deriv t).deriv]; exact hpos t,
      fun t ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; exact (hγ_eq_exp t).symm⟩
    have := hdiff_per t; rw [hk, hk_eq] at this; push_cast at this; linarith
  · let θ₁ : ℝ → ℝ := fun t ↦ -θ₀ t
    have hθ₁_sm : ContDiff ℝ ∞ θ₁ := hθ₀_sm.neg
    have hθ₁_pos : ∀ t : ℝ, 0 < deriv θ₁ t := fun t ↦ by
      have hd : HasDerivAt θ₁ (-angVel t) t := (hθ₀_deriv t).neg
      rw [hd.deriv]; linarith [hneg t]
    have hmono : StrictMono θ₁ := strictMono_of_deriv_pos hθ₁_pos
    have hgt0 : 0 < θ₁ (2 * Real.pi) - θ₁ 0 := sub_pos.mpr (hmono (by positivity))
    have hk_neg : k < 0 := by
      have : (k : ℝ) * (2 * Real.pi) < 0 := by dsimp [θ₁] at hgt0; linarith
      have : (k : ℝ) < 0 := neg_of_mul_neg_left this (by positivity)
      exact_mod_cast this
    have hk_eq : k = -1 := by
      by_contra hne
      have hk_le2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      have hmem : θ₁ 0 + 2 * Real.pi ∈ Icc (θ₁ 0) (θ₁ (2 * Real.pi)) := by
        dsimp [θ₁]; constructor <;> nlinarith [Real.pi_pos]
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        hθ₁_sm.continuous.continuousOn hmem
      have hs_lt : s < 2 * Real.pi := lt_of_le_of_ne hs.2 fun heq ↦ by
        rw [heq] at hθs; dsimp [θ₁] at hθs; nlinarith [Real.pi_pos]
      have hγ_eq : γ s = γ 0 := by
        rw [hγ_eq_exp s, hγ_eq_exp 0]
        have hθs' : θ₀ s = θ₀ 0 - 2 * Real.pi := by dsimp [θ₁] at hθs; linarith
        rw [hθs']
        have : (((θ₀ 0 - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            (θ₀ 0 : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
        rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      have hexp_eq := hφ_inj (by simp [Complex.norm_exp_ofReal_mul_I]) (by simp) hγ_eq
      obtain ⟨m, hm⟩ := eq_add_int_mul_two_pi_of_exp_I_eq hexp_eq
      have hms : s = (m : ℝ) * (2 * Real.pi) := by linarith
      have hm0 : 0 ≤ m := by
        have : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) := by linarith [hs.1]
        have : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left this (by positivity)
        exact_mod_cast this
      have hm1 : m < 1 := by
        have : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
        have : (m : ℝ) < 1 := lt_of_mul_lt_mul_right this (by positivity)
        exact_mod_cast this
      have : m = 0 := by omega
      subst this; simp at hms; subst hms
      linarith [Real.pi_pos]
    refine ⟨true, θ₁, hθ₁_sm, fun t ↦ ?_, hθ₁_pos, fun t ↦ ?_⟩
    · have := hdiff_per t; rw [hk, hk_eq] at this; dsimp [θ₁]; push_cast at this; linarith
    · simp only [↓reduceIte, θ₁]
      rw [show φ (Complex.exp ((t : ℂ) * Complex.I)) = γ t from rfl, hγ_eq_exp t, ← Complex.exp_conj]
      congr 1; simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

/-- Plane (`ℝ × ℝ`) transport of `exists_smooth_circle_lift_diffeomorph_complex`. -/
public theorem exists_smooth_circle_lift_diffeomorph_plane
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {θ_lift : ℝ → ℝ}
    (hθ_smooth : ContDiff ℝ ∞ θ_lift)
    (hθ_per : ∀ t : ℝ, θ_lift (t + 2 * Real.pi) = θ_lift t + 2 * Real.pi)
    (hθ_pos : ∀ t : ℝ, 0 < deriv θ_lift t) :
    ∃ H : Diffeomorph IP IP Plane Plane ∞,
      (∀ p : Plane, ‖Complex.equivRealProdCLM.symm (H p)‖ = ‖Complex.equivRealProdCLM.symm p‖) ∧
      (∀ p : Plane, ‖Complex.equivRealProdCLM.symm p‖ ≤ r₁ → H p = p) ∧
      (∀ r t : ℝ, r₂ ≤ r →
        H (Complex.equivRealProdCLM ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          Complex.equivRealProdCLM ((r : ℂ) * Complex.exp ((θ_lift t : ℂ) * Complex.I))) := by
  obtain ⟨HC, hnorm, hid, houter⟩ :=
    exists_smooth_circle_lift_diffeomorph_complex hr₁ h12 hθ_smooth hθ_per hθ_pos
  let e : Diffeomorph IC IP ℂ Plane ∞ :=
    { toEquiv := Complex.equivRealProdCLM.toEquiv
      contMDiff_toFun := Complex.equivRealProdCLM.contDiff.contMDiff
      contMDiff_invFun := Complex.equivRealProdCLM.symm.contDiff.contMDiff }
  let HP : Diffeomorph IP IP Plane Plane ∞ := e.symm.trans (HC.trans e)
  refine ⟨HP, fun p ↦ ?_, fun p hp ↦ ?_, fun r t hr ↦ ?_⟩
  · change ‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (HC (Complex.equivRealProdCLM.symm p)))‖ = _
    rw [Complex.equivRealProdCLM.symm_apply_apply, hnorm]
  · change Complex.equivRealProdCLM (HC (Complex.equivRealProdCLM.symm p)) = p
    rw [hid _ hp, Complex.equivRealProdCLM.apply_symm_apply]
  · change Complex.equivRealProdCLM (HC (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM _))) = _
    rw [Complex.equivRealProdCLM.symm_apply_apply, houter r t hr]

end MainExtension

end LeanGeometry.Ilmanen1995
