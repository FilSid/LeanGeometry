module

public import LeanGeometry.Geometry.Kahler.SubmersionRegular
public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import LeanGeometry.Geometry.Kahler.FiberDensity
import LeanGeometry.Geometry.Kahler.FiberDensityCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # Logarithmic volume along a diagonal holomorphic flow

In Xu–Zhang Lemma 3.3, a volume invariant under the imaginary flow has
logarithmic second derivative equal to minus twice its Ricci form on the
flow direction. We compute this in affine coordinates, using the exponential
parametrization even at stationary points. The squared complex Jacobian
and the volume normalization contribute only an affine function of time.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Topology ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {d k : ℕ}

/-- Complex Jacobian of a diagonal action, including nonreal weights. -/
theorem det_fderiv_diagonalFlow (c : Fin d → ℂ) (t : ℝ) (y : V(d)) :
    (fderiv ℂ (diagonalFlow c t) y).toLinearMap.det =
      Complex.exp ((∑ j, c j) * t) := by
  let D := Matrix.diagonal (fun j ↦ Complex.exp (c j * t))
  let A := (Matrix.toLin' D).toContinuousLinearMap
  have he : diagonalFlow c t = A := by
    funext z i
    change Complex.exp (c i * t) * z i = Matrix.toLin' D z i
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [he, A.hasFDerivAt.fderiv]
  change (Matrix.toLin' D).det = _
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Finset.sum_mul, Complex.exp_sum]

/-- The real-volume Jacobian has logarithmic slope twice the real trace. -/
theorem normSq_det_fderiv_diagonalFlow (c : Fin d → ℂ) (t : ℝ) (y : V(d)) :
    Complex.normSq (fderiv ℂ (diagonalFlow c t) y).toLinearMap.det =
      Real.exp (2 * (∑ j, (c j).re) * t) := by
  rw [det_fderiv_diagonalFlow, Complex.normSq_eq_norm_sq, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum,
    sq, ← Real.exp_add, two_mul, add_mul]

/-- Pull back a potential to a holomorphic chart of the orbit. Only the
two parameter lines through zero need to describe the orbit at time `s`. -/
theorem hasDerivAt_deriv_comp_of_imaginary_invariant
    {L : V(d) → ℝ} {F : V(k) → V(d)} {u : V(k)} {h : ℝ → ℝ} {s b c : ℝ}
    (hL : ContDiffAt ℝ 2 L (F 0)) (hF : ContDiffAt ℂ 2 F 0)
    (hr : ∀ᶠ r : ℝ in 𝓝 0, h (s + r) = L (F (r • u)) - b * r + c)
    (hi : ∀ᶠ r : ℝ in 𝓝 0, L (F (r • (Complex.I • u))) = L (F 0)) :
    let W := fderiv ℂ F 0 u
    DifferentiableAt ℝ h s ∧
      HasDerivAt (deriv h) (2 * localDDC L (F 0) ![W, Complex.I • W]) s := by
  have hd := hasDerivAt_deriv_of_imaginary_invariant
    (hL.comp 0 (hF.restrict_scalars ℝ)) hr hi
  unfold localDDC at hd
  rw [extDeriv_dC_comp_complex hL hF, map_smul] at hd
  exact hd

variable {m : V(d) → ℝ} {a : Fin d → ℝ}

/-- Xu–Zhang Lemma 3.3 for the real diagonal flow, with any affine
correction. No curvature sign or nonvanishing of the field is needed. -/
theorem hasDerivAt_deriv_log_diagonalFlow (hm : ContDiff ℝ 2 m) (hp : ∀ y, 0 < m y)
    (hi : ∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) = m y)
    (y : V(d)) (b c s : ℝ) :
    let Ψ := diagonalFlow (fun j ↦ (a j : ℂ))
    let h := fun t ↦ Real.log (m (Ψ t y)) + b * t + c
    let W := fun j ↦ (a j : ℂ) * Ψ s y j
    DifferentiableAt ℝ h s ∧ HasDerivAt (deriv h)
      (-2 * (-localDDC (Real.log ∘ m) (Ψ s y) ![W, Complex.I • W])) s := by
  intro Ψ h W
  let u : V(d) := fun j ↦ a j
  let F := fun z : V(d) ↦ fun j ↦ Complex.exp (z j) * Ψ s y j
  have hF : ContDiffAt ℂ 2 F 0 := contDiffAt_pi.mpr fun j ↦
    (contDiffAt_apply ℂ (fun _ : Fin d ↦ ℂ) j 0).cexp.mul contDiffAt_const
  have h₀ : F 0 = Ψ s y := by
    funext j
    simp only [F, Pi.zero_apply, Complex.exp_zero, one_mul]
  have hW : fderiv ℂ F 0 u = W := by
    funext j
    have hj := ((hasFDerivAt_apply (𝕜 := ℂ) j (0 : V(d))).cexp.mul_const (Ψ s y j)).fderiv
    change fderiv ℂ (fun z ↦ F z j) 0 = _ at hj
    rw [fderiv_apply (hF.differentiableAt two_ne_zero)] at hj
    change ((ContinuousLinearMap.proj j).comp (fderiv ℂ F 0)) u = _
    rw [hj]
    simp only [Pi.zero_apply, Complex.exp_zero, one_smul, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, u, W, mul_comm]
  have hr (r : ℝ) : F (r • u) = Ψ (s + r) y := by
    rw [add_comm, Ψ.map_add]
    funext j
    change Complex.exp (r • (a j : ℂ)) * Ψ s y j =
      Complex.exp ((a j : ℂ) * r) * Ψ s y j
    rw [Complex.real_smul, mul_comm (r : ℂ)]
  have hi' (r : ℝ) : F (r • (Complex.I • u)) =
      diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) r (Ψ s y) := by
    funext j
    change Complex.exp (r • (Complex.I * (a j : ℂ))) * Ψ s y j =
      Complex.exp (Complex.I * (a j : ℂ) * r) * Ψ s y j
    rw [Complex.real_smul, mul_comm (r : ℂ)]
  rw [neg_mul_neg, ← hW, ← h₀]
  refine hasDerivAt_deriv_comp_of_imaginary_invariant (b := -b) (c := b * s + c)
    (hm.contDiffAt.log (hp _).ne') hF ?_ ?_
  · filter_upwards with r
    simp only [h, hr, Function.comp_apply]
    ring
  · filter_upwards with r
    simp only [Function.comp_apply, hi', hi, h₀]

/-- Nonnegative curvature makes each affine normalization of the log
density concave on any interval, including the entire real line. -/
theorem concaveOn_log_diagonalFlow (hm : ContDiff ℝ 2 m) (hp : ∀ y, 0 < m y)
    (hi : ∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) = m y)
    (hcurv : ∀ z v, 0 ≤ -localDDC (Real.log ∘ m) z ![v, Complex.I • v])
    (y : V(d)) (b c : ℝ) {D : Set ℝ} (hD : Convex ℝ D) :
    ConcaveOn ℝ D (fun t ↦
      Real.log (m (diagonalFlow (fun j ↦ (a j : ℂ)) t y)) + b * t + c) := by
  have hd := hasDerivAt_deriv_log_diagonalFlow hm hp hi y b c
  refine concaveOn_of_deriv2_nonpos' hD (fun t _ ↦ (hd t).1.differentiableWithinAt)
    (fun t _ ↦ (hd t).2.differentiableAt.differentiableWithinAt) ?_
  intro t _
  rw [Function.iterate_succ_apply, Function.iterate_one, (hd t).2.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hcurv _ _)

/-- A lower bound even just at the nonnegative integers suffices for
monotonicity on the right half-line, including the derivative at zero. -/
theorem monotoneOn_log_diagonalFlow (hm : ContDiff ℝ 2 m) (hp : ∀ y, 0 < m y)
    (hi : ∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) = m y)
    (hcurv : ∀ z v, 0 ≤ -localDDC (Real.log ∘ m) z ![v, Complex.I • v])
    (y : V(d)) (b c : ℝ) :
    let h := fun t ↦ Real.log (m (diagonalFlow (fun j ↦ (a j : ℂ)) t y)) + b * t + c
    (∃ l, ∀ n : ℕ, l ≤ h n) → MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t := by
  rintro h ⟨l, hl⟩
  have hc : ConcaveOn ℝ (Ici 0) h := concaveOn_log_diagonalFlow hm hp hi hcurv y b c
    (convex_Ici _)
  have hmono := monotoneOn_of_concaveOn_of_nat_lower_bound hc hl
  refine ⟨hmono, ?_⟩
  intro t ht
  have hd := (hasDerivAt_deriv_log_diagonalFlow hm hp hi y b c t).1.hasDerivAt
  have hu : t + 1 ∈ Ici (0 : ℝ) := ht.trans (lt_add_one t).le
  refine le_trans ?_ (hc.slope_le_of_hasDerivAt ht hu (lt_add_one t) hd)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono ht hu (lt_add_one t).le))
    (sub_nonneg.mpr (lt_add_one t).le)

/-- The logarithm of the normalized pullback volume relative to the
positive reference density `b` at `y`. The exponent `α` is independent of
the coordinate weights `a`. -/
@[expose] noncomputable def logDiagonalFlowDensity
    (m : V(d) → ℝ) (a : Fin d → ℝ) (α b : ℝ) (y : V(d)) (s : ℝ) : ℝ :=
  let Ψ := diagonalFlow (fun j ↦ (a j : ℂ))
  Real.log (Real.exp (-α * s) *
    (Complex.normSq (fderiv ℂ (Ψ s) y).toLinearMap.det * m (Ψ s y)) / b)

/-- The contribution of the complex Jacobian, the normalization and
the reference density is affine in time. -/
theorem logDiagonalFlowDensity_eq (hp : ∀ y, 0 < m y) (a : Fin d → ℝ)
    (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) :
    logDiagonalFlowDensity m a α b y = fun s ↦
      Real.log (m (diagonalFlow (fun j ↦ (a j : ℂ)) s y)) +
        (2 * (∑ j, a j) - α) * s + -Real.log b := by
  funext s
  simp only [logDiagonalFlowDensity, normSq_det_fderiv_diagonalFlow, Complex.ofReal_re]
  rw [Real.log_div (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (hp _))).ne' hb.ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) (hp _)).ne',
    Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp, Real.log_exp]
  ring

/-- The exact second derivative for the normalized pullback volume. -/
theorem hasDerivAt_deriv_logDiagonalFlowDensity (hm : ContDiff ℝ 2 m)
    (hp : ∀ y, 0 < m y)
    (hi : ∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) = m y)
    (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) (s : ℝ) :
    let Ψ := diagonalFlow (fun j ↦ (a j : ℂ))
    let W := fun j ↦ (a j : ℂ) * Ψ s y j
    HasDerivAt (deriv (logDiagonalFlowDensity m a α b y))
      (-2 * (-localDDC (Real.log ∘ m) (Ψ s y) ![W, Complex.I • W])) s := by
  rw [logDiagonalFlowDensity_eq hp a α hb y]
  exact (hasDerivAt_deriv_log_diagonalFlow hm hp hi y _ _ s).2

/-- Xu–Zhang Lemma 3.3 on the nonnegative half-line for the normalized
pullback volume, with arbitrary exponential normalization. -/
theorem concaveOn_logDiagonalFlowDensity (hm : ContDiff ℝ 2 m) (hp : ∀ y, 0 < m y)
    (hi : ∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) = m y)
    (hcurv : ∀ z v, 0 ≤ -localDDC (Real.log ∘ m) z ![v, Complex.I • v])
    (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) :
    let h := logDiagonalFlowDensity m a α b y
    ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
      MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t) := by
  rw [logDiagonalFlowDensity_eq hp a α hb y]
  refine ⟨concaveOn_log_diagonalFlow hm hp hi hcurv y _ _ (convex_Ici _), ?_⟩
  rintro ⟨l, hl⟩
  exact monotoneOn_log_diagonalFlow hm hp hi hcurv y _ _ ⟨l, fun n ↦ hl n (Nat.cast_nonneg n)⟩

end LeanGeometry.Kahler
