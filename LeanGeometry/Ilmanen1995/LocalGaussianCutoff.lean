module

public import LeanGeometry.Huisken1990.Gaussian
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive-part cubic cutoff for local Gaussian monotonicity

Write the position relative to the spatial center. With material velocity
equal to the mean curvature vector, the shifted quadratic argument of the
cutoff obeys the heat equation. The time correction is twice the surface
dimension, so it is four for surfaces.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Set
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_posPart_pow {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ n)
      ((n : ℝ) * (max 0 u) ^ (n - 1)) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hn₀ : n ≠ 0 := by omega
    have hn₁ : n - 1 ≠ 0 := by omega
    rw [max_eq_left h.le, zero_pow hn₁, mul_zero]
    apply (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [max_eq_left hx.le, hn₀]
  · have hn₀ : n ≠ 0 := by omega
    have hn₁ : n - 1 ≠ 0 := by omega
    rw [max_self, zero_pow hn₁, mul_zero]
    have hleft : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ n) 0 (Iic 0) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr_of_mem ?_ self_mem_Iic
      intro x hx
      simp [max_eq_left (show x ≤ 0 from hx), hn₀]
    have hright : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ n) 0 (Ici 0) 0 := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ n) 0 0 := by
        simpa [hn₁] using hasDerivAt_pow n (0 : ℝ)
      refine hd.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro x hx
      simp [max_eq_right (show 0 ≤ x from hx)]
    simpa [Iic_union_Ici] using hleft.union hright
  · rw [max_eq_right h.le]
    apply (hasDerivAt_pow n u).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp [max_eq_right hx.le]

private theorem contDiff_posPart_pow {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℝ 1 (fun x : ℝ ↦ (max 0 x) ^ n) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_posPart_pow hn x).differentiableAt, ?_⟩
  have hDer : deriv (fun x : ℝ ↦ (max 0 x) ^ n) =
      fun x ↦ (n : ℝ) * (max 0 x) ^ (n - 1) :=
    funext fun x ↦ (hasDerivAt_posPart_pow hn x).deriv
  rw [hDer]
  exact continuous_const.mul ((continuous_const.max continuous_id).pow _)

/-- The parabolically shrinking squared-radius argument of the cutoff, with
position already shifted by the spatial center. -/
@[expose] public noncomputable def eckerCutoffArgument (k : ℕ) (R tRef : ℝ) (x : E) (t : ℝ) : ℝ :=
  R ^ 2 - ‖x‖ ^ 2 - 2 * (k : ℝ) * (t - tRef)

/-- The compactly supported spatial cutoff used in the local formula. -/
@[expose] public noncomputable def eckerCutoff (k : ℕ) (R tRef : ℝ) (x : E) (t : ℝ) : ℝ :=
  (max 0 (eckerCutoffArgument k R tRef x t)) ^ 3

/-- The ambient gradient of the cutoff at fixed time. Its tangential
projection is the surface gradient. -/
@[expose] public noncomputable def eckerCutoffGradient (k : ℕ) (R tRef : ℝ)
    (x : E) (t : ℝ) : E :=
  (-6 * (max 0 (eckerCutoffArgument k R tRef x t)) ^ 2) • x

private theorem contDiff_eckerCutoffArgument (k : ℕ) (R tRef t : ℝ) :
    ContDiff ℝ 1 (fun x : E ↦ eckerCutoffArgument k R tRef x t) := by
  unfold eckerCutoffArgument
  exact (contDiff_const.sub (contDiff_id.norm_sq ℝ)).sub contDiff_const

/-- The cutoff is continuously differentiable in ambient space. -/
public theorem contDiff_eckerCutoff (k : ℕ) (R tRef t : ℝ) :
    ContDiff ℝ 1 (fun x : E ↦ eckerCutoff k R tRef x t) :=
  (contDiff_posPart_pow (n := 3) (by omega)).comp (contDiff_eckerCutoffArgument k R tRef t)

/-- The cutoff is jointly C¹ in the shifted position and time. -/
public theorem contDiff_eckerCutoff_spacetime (k : ℕ) (R tRef : ℝ) :
    ContDiff ℝ 1 (fun z : E × ℝ ↦ eckerCutoff k R tRef z.1 z.2) := by
  have hspace : ContDiff ℝ 1 (fun z : E × ℝ ↦ ‖z.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have htime : ContDiff ℝ 1 (fun z : E × ℝ ↦ 2 * (k : ℝ) * (z.2 - tRef)) :=
    contDiff_const.mul (contDiff_snd.sub contDiff_const)
  have hq : ContDiff ℝ 1 (fun z : E × ℝ ↦ eckerCutoffArgument k R tRef z.1 z.2) :=
    (contDiff_const.sub hspace).sub htime
  exact (contDiff_posPart_pow (n := 3) (by omega)).comp hq

/-- The spatial cutoff gradient is continuously differentiable on the
entire ambient space, including the boundary of the cutoff. -/
public theorem contDiff_eckerCutoffGradient (k : ℕ) (R tRef t : ℝ) :
    ContDiff ℝ 1 (fun x : E ↦ eckerCutoffGradient k R tRef x t) := by
  unfold eckerCutoffGradient
  exact (contDiff_const.mul ((contDiff_posPart_pow (n := 2) (by omega)).comp
    (contDiff_eckerCutoffArgument k R tRef t))).smul contDiff_id

/-- Both the cutoff and its spatial gradient vanish at and outside the
radius at any time on or after the reference time. -/
public theorem eckerCutoff_and_gradient_eq_zero_of_radius_le (k : ℕ)
    {R tRef t : ℝ} {x : E} (hR : 0 ≤ R) (ht : tRef ≤ t) (hx : R ≤ ‖x‖) :
    eckerCutoff k R tRef x t = 0 ∧ eckerCutoffGradient k R tRef x t = 0 := by
  have hs : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR hx _
  have htime : 0 ≤ 2 * (k : ℝ) * (t - tRef) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ht)
  have h : eckerCutoffArgument k R tRef x t ≤ 0 := by
    unfold eckerCutoffArgument
    linarith
  simp [eckerCutoff, eckerCutoffGradient, max_eq_left h]

omit [InnerProductSpace ℝ E] in
/-- The cutoff normalized to value one at the spatial center at the
reference time. -/
public theorem inv_radius_pow_mul_eckerCutoff {R : ℝ} (hR : 0 < R)
    (k : ℕ) (tRef : ℝ) (x : E) (t : ℝ) :
    (R ^ 6)⁻¹ * eckerCutoff k R tRef x t =
      (max (1 - (‖x‖ ^ 2 + 2 * (k : ℝ) * (t - tRef)) / R ^ 2) 0) ^ 3 := by
  let q := eckerCutoffArgument k R tRef x t
  have hq : 1 - (‖x‖ ^ 2 + 2 * (k : ℝ) * (t - tRef)) / R ^ 2 = q / R ^ 2 := by
    dsimp [q, eckerCutoffArgument]
    field_simp [hR.ne']
    ring
  have hnorm : max (q / R ^ 2) 0 = (R ^ 2)⁻¹ * max 0 q := by
    by_cases h : q ≤ 0
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg R)), max_eq_left h, mul_zero]
    · rw [max_eq_left (div_nonneg (le_of_not_ge h) (sq_nonneg R)),
        max_eq_right (le_of_not_ge h), div_eq_mul_inv, mul_comm]
  rw [hq, hnorm, mul_pow, inv_pow, ← pow_mul]
  rfl

/-- Material time differentiation of the true moving cutoff, including at
its zero boundary. The input vector is the instantaneous material velocity. -/
public theorem hasDerivAt_eckerCutoff_path (k : ℕ) (R tRef : ℝ)
    {F : ℝ → E} {H : E} {t : ℝ} (hF : HasDerivAt F H t) :
    HasDerivAt (fun s ↦ eckerCutoff k R tRef (F s) s)
      (3 * (max 0 (eckerCutoffArgument k R tRef (F t) t)) ^ 2 *
        (-2 * ⟪F t, H⟫_ℝ - 2 * (k : ℝ))) t := by
  have htime := ((hasDerivAt_id t).sub_const tRef).const_mul (2 * (k : ℝ))
  have hq : HasDerivAt (fun s ↦ eckerCutoffArgument k R tRef (F s) s)
      (-2 * ⟪F t, H⟫_ℝ - 2 * (k : ℝ)) t := by
    convert (hF.norm_sq.const_sub (R ^ 2)).sub htime using 1
    · funext s
      rfl
    · simp only [mul_one, neg_mul]
  have hp := hasDerivAt_posPart_pow (n := 3) (by omega)
    (eckerCutoffArgument k R tRef (F t) t)
  have hc := hp.comp_of_eq t hq rfl
  change HasDerivAt (fun s ↦ eckerCutoff k R tRef (F s) s) _ t at hc
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using hc

/-- The displayed cutoff gradient is the actual spatial differential via
the ambient inner product. -/
public theorem hasFDerivAt_eckerCutoff (k : ℕ) (R tRef t : ℝ) (x : E) :
    HasFDerivAt (fun y ↦ eckerCutoff k R tRef y t)
      (innerSL ℝ (eckerCutoffGradient k R tRef x t)) x := by
  have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2)).sub_const
    (2 * (k : ℝ) * (t - tRef))
  have h := (hasDerivAt_posPart_pow (n := 3) (by omega)
    (eckerCutoffArgument k R tRef x t)).hasFDerivAt.comp x hq
  have hd : HasFDerivAt (fun y ↦ eckerCutoff k R tRef y t) _ x := h
  apply hd.congr_fderiv
  ext v
  simp [eckerCutoffGradient, eckerCutoffArgument]
  ring

/-- The spatial differential evaluated in an ambient direction. -/
public theorem fderiv_eckerCutoff_apply (k : ℕ) (R tRef t : ℝ) (x v : E) :
    fderiv ℝ (fun y ↦ eckerCutoff k R tRef y t) x v =
      ⟪eckerCutoffGradient k R tRef x t, v⟫_ℝ := by
  rw [(hasFDerivAt_eckerCutoff k R tRef t x).fderiv, innerSL_apply_apply]

private theorem hasFDerivAt_eckerCutoffGradient (k : ℕ) (R tRef t : ℝ) (x : E) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (fun y ↦ eckerCutoffGradient k R tRef y t) L x ∧
      ∀ v : E, L v =
        (24 * max 0 (eckerCutoffArgument k R tRef x t) * ⟪x, v⟫_ℝ) • x +
          (-6 * (max 0 (eckerCutoffArgument k R tRef x t)) ^ 2) • v := by
  have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2)).sub_const
    (2 * (k : ℝ) * (t - tRef))
  have h := ((hasDerivAt_posPart_pow (n := 2) (by omega)
    (eckerCutoffArgument k R tRef x t)).hasFDerivAt.comp x hq).const_mul (-6)
  have hGrad := h.smul (hasFDerivAt_id x)
  refine ⟨_, hGrad, fun v ↦ ?_⟩
  simp [eckerCutoffArgument, smul_eq_mul]
  rw [add_comm]
  congr 2
  ring

/-- The ambient derivative of the cutoff's gradient. The formula is valid
even at the moving boundary of its support. -/
public theorem fderiv_eckerCutoffGradient_apply (k : ℕ) (R tRef t : ℝ) (x v : E) :
    fderiv ℝ (fun y ↦ eckerCutoffGradient k R tRef y t) x v =
      (24 * max 0 (eckerCutoffArgument k R tRef x t) * ⟪x, v⟫_ℝ) • x +
        (-6 * (max 0 (eckerCutoffArgument k R tRef x t)) ^ 2) • v := by
  obtain ⟨L, hL, hFormula⟩ := hasFDerivAt_eckerCutoffGradient k R tRef t x
  rw [hL.fderiv, hFormula]

/-- The spatial cutoff gradient is differentiable even on the moving
boundary, so it can be included in a spatial divergence test field. -/
public theorem differentiableAt_eckerCutoffGradient (k : ℕ) (R tRef t : ℝ) (x : E) :
    DifferentiableAt ℝ (fun y ↦ eckerCutoffGradient k R tRef y t) x := by
  obtain ⟨_, hL, _⟩ := hasFDerivAt_eckerCutoffGradient k R tRef t x
  exact hL.differentiableAt

/-- The Laplace–Beltrami operator on an ambient scalar restriction is the
tangential Hessian trace plus its ambient gradient paired with mean
curvature. Here the scalar restriction is the moving cutoff at fixed time. -/
@[expose] public noncomputable def eckerCutoffLaplacian {k : ℕ} (R tRef : ℝ)
    (b : Fin k → E) (H x : E) (t : ℝ) : ℝ :=
  (∑ i, ⟪b i, fderiv ℝ (fun y ↦ eckerCutoffGradient k R tRef y t) x (b i)⟫_ℝ) +
    ⟪eckerCutoffGradient k R tRef x t, H⟫_ℝ

/-- Exact heat expression of the Ecker cutoff under material velocity equal
to mean curvature. The only surviving term is the negative tangential
gradient square contribution of the positive-part cubic. -/
public theorem deriv_sub_eckerCutoffLaplacian_eq {k : ℕ} (R tRef : ℝ)
    {F : ℝ → E} {H : E} {t : ℝ} (hF : HasDerivAt F H t)
    (b : Fin k → E) (hb : Orthonormal ℝ b) :
    deriv (fun s ↦ eckerCutoff k R tRef (F s) s) t -
      eckerCutoffLaplacian R tRef b H (F t) t =
    -24 * max 0 (eckerCutoffArgument k R tRef (F t) t) *
      (∑ i, ⟪F t, b i⟫_ℝ ^ 2) := by
  rw [(hasDerivAt_eckerCutoff_path k R tRef hF).deriv]
  unfold eckerCutoffLaplacian
  simp_rw [fderiv_eckerCutoffGradient_apply]
  simp only [eckerCutoffGradient,
    inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hb.norm_eq_one, one_pow, mul_one]
  let u := max 0 (eckerCutoffArgument k R tRef (F t) t)
  have hSum : (∑ i : Fin k, (24 * u * ⟪F t, b i⟫_ℝ * ⟪b i, F t⟫_ℝ + -6 * u ^ 2)) =
      24 * u * (∑ i : Fin k, ⟪F t, b i⟫_ℝ ^ 2) + (k : ℝ) * (-6 * u ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) (F t)]
      ring
    · simp [nsmul_eq_mul]
  rw [hSum]
  ring

/-- The parabolically shrinking positive-part cubic cutoff is a subsolution
along mean curvature flow, with no boundary regularity loss at the cutoff. -/
public theorem deriv_eckerCutoff_le_eckerCutoffLaplacian {k : ℕ} (R tRef : ℝ)
    {F : ℝ → E} {H : E} {t : ℝ} (hF : HasDerivAt F H t)
    (b : Fin k → E) (hb : Orthonormal ℝ b) :
    deriv (fun s ↦ eckerCutoff k R tRef (F s) s) t ≤
      eckerCutoffLaplacian R tRef b H (F t) t := by
  apply sub_nonpos.mp
  rw [deriv_sub_eckerCutoffLaplacian_eq R tRef hF b hb]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_left _ _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

end LeanGeometry.Ilmanen1995
