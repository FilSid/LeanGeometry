module

public import LeanGeometry.Geometry.Complex.Wirtinger
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # The antiholomorphic differential of a scalar test on a fiber

The coefficient column is indexed by antiholomorphic coordinates, as
are the rows of the metric. Its vanishing is the Cauchy–Riemann equation.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- The antiholomorphic differential as a column of coefficients. -/
@[expose] noncomputable def barCoeffs (f : V → ℂ) (z : V) : V :=
  fun i ↦ wirtingerBar f z (Pi.single i 1)

private theorem complex_smul_eval (D : V →L[ℝ] ℂ) (c : ℂ) (v : V) :
    D (c • v) = (c.re : ℂ) * D v + (c.im : ℂ) * D (I • v) := by
  have he : c • v = c.re • v + c.im • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
  rw [he, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private theorem bar_smul (f : V → ℂ) (z v : V) (c : ℂ) :
    wirtingerBar f z (c • v) = star c * wirtingerBar f z v := by
  rw [wirtingerBar, wirtingerBar, smul_comm I c, complex_smul_eval _ c v, complex_smul_eval _ c (I • v),
    smul_smul I I, I_mul_I, neg_one_smul, map_neg]
  simp only [smul_eq_mul]
  conv_rhs => lhs; rw [← Complex.re_add_im (star c), Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring!

/-- Evaluate the differential on a vector in the coordinate basis. -/
theorem barCoeffs_dotProduct (f : V → ℂ) (z v : V) :
    star v ⬝ᵥ barCoeffs f z = wirtingerBar f z v := by
  have hv : ∑ k, v k • (Pi.single k 1 : V) = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).sum_repr v
  conv_rhs => arg 3; rw [← hv]
  simp only [dotProduct, Pi.star_apply, barCoeffs, ← bar_smul]
  simp only [wirtingerBar, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]

variable {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}

/-- In holomorphic coordinates the antiholomorphic covector is pulled
back by the conjugate transpose of the Jacobian. -/
theorem barCoeffs_comp {P : V → V} (hf : DifferentiableAt ℝ f (P z))
    (hp : DifferentiableAt ℂ P z) :
    barCoeffs (f ∘ P) z =
      (LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap)ᴴ *ᵥ barCoeffs f (P z) := by
  let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
  have hJ (v : V) : J *ᵥ v = fderiv ℂ P z v := LinearMap.toMatrix'_mulVec _ v
  have he (v : V) : star v ⬝ᵥ (Jᴴ *ᵥ barCoeffs f (P z)) =
      star v ⬝ᵥ barCoeffs (f ∘ P) z := by
    rw [dotProduct_mulVec, ← star_mulVec, hJ, barCoeffs_dotProduct, barCoeffs_dotProduct,
      wirtingerBar, wirtingerBar, fderiv_comp z hf (hp.restrictScalars ℝ),
      hp.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  funext i
  simpa only [Pi.star_single, star_one, single_dotProduct, one_mul] using
    (he (Pi.single i 1)).symm

/-- The coefficient column vanishes exactly at complex differentiable points. -/
theorem barCoeffs_eq_zero_iff (hf : DifferentiableAt ℝ f z) :
    barCoeffs f z = 0 ↔ DifferentiableAt ℂ f z := by
  constructor
  · intro hz
    have hi (v : V) : fderiv ℝ f z (I • v) = I * fderiv ℝ f z v := by
      have h := barCoeffs_dotProduct f z (I • v)
      rw [hz, dotProduct_zero, wirtingerBar, smul_smul, I_mul_I, neg_one_smul,
        map_neg, smul_eq_mul, smul_eq_mul, mul_neg, ← sub_eq_add_neg] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero two_ne_zero))
    let L : V →L[ℂ] ℂ :=
      { toFun := fderiv ℝ f z
        map_add' := map_add _
        map_smul' := fun c v ↦ by
          rw [complex_smul_eval, hi, ← mul_assoc, ← add_mul, re_add_im]
          rfl
        cont := (fderiv ℝ f z).continuous }
    exact (differentiableAt_iff_restrictScalars ℝ hf).mpr ⟨L, rfl⟩
  intro hc
  funext i
  simp only [barCoeffs, wirtingerBar, hc.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul I I,
    I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, Pi.zero_apply]

theorem barCoeffs_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    barCoeffs (f + g) z = barCoeffs f z + barCoeffs g z := by
  funext i
  simp only [barCoeffs, wirtingerBar, fderiv_add hf hg, _root_.add_apply,
    Pi.add_apply, smul_eq_mul]
  ring

theorem barCoeffs_smul (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    barCoeffs (c • f) z = c • barCoeffs f z := by
  funext i
  simp only [barCoeffs, wirtingerBar, fderiv_const_smul hf, _root_.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem barCoeffs_smooth (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (barCoeffs f) z := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  refine contDiffAt_pi.mpr fun i ↦ ?_
  let v : V := Pi.single i 1
  exact ((hd.clm_apply (contDiffAt_const (c := v))).add
    ((hd.clm_apply (contDiffAt_const (c := I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹

end LeanGeometry.Kahler
