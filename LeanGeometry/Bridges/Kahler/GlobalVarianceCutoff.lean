module

public import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy
public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Bridges.Kahler.FiberVariancePullback
import Mathlib.Tactic.Linarith

/-! # Lower bound for a cutoff test of the weighted complex Laplacian

Completing a Hermitian square bounds the real part of the mixed energy
of a function and its product with a squared cutoff. Only the derivative
of the cutoff occurs in the error.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Matrix
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem cutoff_lower {A : M} (ha : A.PosSemidef) (p q : V) (r : ℝ) (u : ℂ) :
    -(star q ⬝ᵥ (A *ᵥ q)).re * ‖u‖ ^ 2 ≤
      (star p ⬝ᵥ (A *ᵥ ((r : ℂ) ^ 2 • p + (2 * r * u) • q))).re := by
  have h := (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg ((r : ℂ) • p + u • q))).1
  rw [star_add, star_smul, star_smul, mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, ← star_hermitian_pairing ha.isHermitian p q]
    at h
  rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    ← normSq_eq_norm_sq, normSq_apply]
  simp only [smul_eq_mul, Complex.star_def, conj_ofReal, sq, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, conj_re, conj_im, zero_mul, mul_zero, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at h ⊢
  linarith only [h]

private theorem barCoeffs_mul {f g : V → ℂ} {z : V} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    barCoeffs (fun y ↦ f y * g y) z = f z • barCoeffs g z + g z • barCoeffs f z := by
  funext i
  simp only [barCoeffs, wirtingerBar, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem real_leading_term (hw : IsPositiveForm w) (χ : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let b := barCoeffs (ofRealCLM ∘ χ ∘ e.val.symm) z
    (star b ⬝ᵥ ((metricMatrix w e z)⁻¹ *ᵥ b)).re =
      hw.gradientSq χ (e.val.symm z) / 2 := by
  intro b
  let A := metricMatrix w e z
  let Q := hw.chartGradient χ e z
  have hb : b = A *ᵥ Q := by
    apply barCoeffs_eq_of_real_pairing
    intro v
    rw [fderiv_comp z ofRealCLM.differentiableAt
      ((smooth_in_chart χ e hz).differentiableAt (by simp)), ContinuousLinearMap.fderiv]
    change ((fderiv ℝ (χ ∘ e.val.symm) z v : ℝ) : ℂ) = _
    rw [← hw.chartGradient_pairing χ e hz, metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul,
      smul_eq_mul, I_mul_im, star_mulVec, (hw.posDef e hz).isHermitian.eq, ← dotProduct_mulVec]
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  rw [hb, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, star_mulVec,
    (hw.posDef e hz).isHermitian.eq, ← dotProduct_mulVec, hw.gradientSq_apply χ e hz,
    metricMatrix_eval _ _ hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im, mul_div_cancel_left₀
      _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Caccioppoli lower bound for a squared real cutoff multiplying a complex function. -/
theorem barEnergy_cutoff_lower (hw : IsPositiveForm w) (χ : FunR) (u t : FunC)
    (ht : ∀ x, t x = (χ x : ℂ) ^ 2 * u x) (x : X) :
    let e := achart V x
    (-(hw.gradientSq χ x / 2)) * ‖u x‖ ^ 2 ≤
      (star (barCoeffs (u ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient t e (e.val x)).re := by
  intro e
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  let f := ofRealCLM ∘ χ ∘ e.val.symm
  let g := u ∘ e.val.symm
  have hf : DifferentiableAt ℝ f z := ofRealCLM.differentiableAt.comp z
    ((smooth_in_chart χ e hz).differentiableAt (by simp))
  have hg : DifferentiableAt ℝ g z := (smooth_complex_in_chart u e hz).differentiableAt (by simp)
  have ht' : t ∘ e.val.symm = fun y ↦ f y * f y * g y := by
    funext y
    rw [Function.comp_apply, ht, sq]
    rfl
  have h : barCoeffs (t ∘ e.val.symm) z =
      (χ x : ℂ) ^ 2 • barCoeffs g z + (2 * χ x * u x) • barCoeffs f z := by
    rw [ht', barCoeffs_mul (hf.fun_mul hf) hg, barCoeffs_mul hf hf,
      show f z = (χ x : ℂ) by simp [f, z, e.val.left_inv hx],
      show g z = u x by simp [g, z, e.val.left_inv hx], ← two_smul ℂ, smul_smul, smul_smul,
      mul_comm (u x), sq, mul_assoc (2 : ℂ), mul_comm (u x), ← mul_assoc]
  have he := hw.real_leading_term χ e hz
  rw [e.val.left_inv hx] at he
  rw [chartBarGradient, h, ← he]
  exact cutoff_lower (hw.posDef e hz).inv.posSemidef _ _ _ _

end LeanGeometry.Kahler.IsPositiveForm
