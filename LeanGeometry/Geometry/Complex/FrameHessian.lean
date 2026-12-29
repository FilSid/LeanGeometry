module

public import LeanGeometry.Geometry.Complex.Wirtinger
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# A frame trace of the real Hessian as a mixed Wirtinger derivative

The identity is vector-valued and allows singular changes of frame.
The column index of a Levi matrix is the holomorphic direction.
-/

public section

namespace KAWA

open Matrix Complex
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "V" => (Fin n → ℂ)

private theorem frame_expansion (v : V) : ∑ k, v k • (Pi.single k 1 : V) = v := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).sum_repr v

private theorem frame_smul (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]

private theorem wirtinger_expand (H : V → F) (z v : V) :
    wirtinger H z v = ∑ k, v k • wirtinger H z (Pi.single k 1) := by
  let D := fderiv ℝ H z
  let L : V →L[ℝ] F :=
    (2 : ℂ)⁻¹ • (D - I • D.comp (I • ContinuousLinearMap.id ℝ V))
  have hI (u : V) : L (I • u) = I • L u := by
    change (2 : ℂ)⁻¹ • (D (I • u) - I • D (I • I • u)) =
      I • (2 : ℂ)⁻¹ • (D u - I • D (I • u))
    rw [smul_smul I I, I_mul_I, neg_one_smul, map_neg, smul_neg, sub_neg_eq_add,
      smul_comm I (2 : ℂ)⁻¹, smul_sub, smul_smul I I, I_mul_I, neg_one_smul,
      sub_neg_eq_add, add_comm]
  change L v = ∑ k, v k • L (Pi.single k 1)
  conv_lhs => rw [← frame_expansion v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frame_smul, map_add, map_smul, map_smul, hI, ← Complex.coe_smul,
    ← Complex.coe_smul (v k).im, smul_smul, ← add_smul, Complex.re_add_im]

private theorem wirtingerBar_expand (H : V → F) (z v : V) :
    wirtingerBar H z v = ∑ k, star (v k) • wirtingerBar H z (Pi.single k 1) := by
  let D := fderiv ℝ H z
  let L : V →L[ℝ] F :=
    (2 : ℂ)⁻¹ • (D + I • D.comp (I • ContinuousLinearMap.id ℝ V))
  have hI (u : V) : L (I • u) = -(I • L u) := by
    change (2 : ℂ)⁻¹ • (D (I • u) + I • D (I • I • u)) =
      -(I • (2 : ℂ)⁻¹ • (D u + I • D (I • u)))
    rw [smul_smul I I, I_mul_I, neg_one_smul, map_neg, smul_neg,
      smul_comm I (2 : ℂ)⁻¹, smul_add I, smul_smul I I, I_mul_I, neg_one_smul,
      ← smul_neg (2 : ℂ)⁻¹, neg_add_rev, neg_neg]
  change L v = ∑ k, star (v k) • L (Pi.single k 1)
  conv_lhs => rw [← frame_expansion v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frame_smul, map_add, map_smul, map_smul, hI, smul_neg, ← neg_smul,
    ← Complex.coe_smul, ← Complex.coe_smul (-(v k).im), smul_smul, ← add_smul]
  conv_rhs => lhs; rw [← Complex.re_add_im (star (v k)), Complex.star_def, Complex.conj_re,
    Complex.conj_im]

variable {H : (Fin n → ℂ) → F} {z : Fin n → ℂ}

private theorem frame_diagonal (hH : ContDiffAt ℝ 2 H z) (v : V) :
    (4 : ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ H) z v v +
      fderiv ℝ (fderiv ℝ H) z (I • v) (I • v)) =
      wirtingerBar (fun y ↦ wirtinger H y v) z v := by
  have hs := hH.isSymmSndFDerivAt (by simp)
  rw [wirtingerBar, fderiv_wirtinger_apply hH, fderiv_wirtinger_apply hH,
    hs.eq v (I • v), smul_comm I (2 : ℂ)⁻¹, smul_sub I, smul_smul I I,
    I_mul_I, neg_one_smul, sub_neg_eq_add, ← smul_add, ← add_assoc, sub_add_cancel,
    smul_smul, ← Complex.coe_smul, Complex.ofReal_inv]
  norm_num

private theorem frame_mixed (hH : ContDiffAt ℝ 2 H z) (u v : V) :
    wirtingerBar (fun y ↦ wirtinger H y v) z u =
      ∑ k, ∑ l, (v k * star (u l)) •
        wirtingerBar (fun y ↦ wirtinger H y (Pi.single k 1)) z (Pi.single l 1) := by
  let A := fun k (y : V) ↦ wirtinger H y (Pi.single k 1)
  have hd (k : Fin n) : DifferentiableAt ℝ (A k) z := differentiableAt_wirtinger hH _
  have he : (fun y ↦ wirtinger H y v) = (fun y ↦ ∑ k, v k • A k y) :=
    funext fun y ↦ wirtinger_expand H y v
  have hsum : wirtingerBar (fun y ↦ ∑ k, v k • A k y) z u =
      ∑ k, v k • wirtingerBar (A k) z u := by
    unfold wirtingerBar
    erw [fderiv_fun_sum (fun k _ ↦ (hd k).const_smul (v k))]
    simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_smul (hd k), _root_.smul_apply, _root_.smul_apply,
      smul_comm I (v k), ← smul_add, smul_comm (2 : ℂ)⁻¹ (v k)]
  rw [he, hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wirtingerBar_expand (A k), Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_smul _ _ _

/-- Contract the mixed derivative of any twice differentiable complex
vector-valued function against the Gram matrix of the chosen columns.
Neither invertibility of the frame nor completeness of the target is needed. -/
theorem sum_frame_hessian_eq_wirtingerBar (hH : ContDiffAt ℝ 2 H z)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    (∑ a : Fin n, (4 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ H) z (fun i ↦ P i a) (fun i ↦ P i a) +
       fderiv ℝ (fderiv ℝ H) z (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))) =
      ∑ k, ∑ l, (P * Pᴴ) k l •
        wirtingerBar (fun y ↦ wirtinger H y (Pi.single k 1)) z (Pi.single l 1) := by
  refine (Finset.sum_congr rfl (fun a _ ↦
    (frame_diagonal hH (fun i ↦ P i a)).trans (frame_mixed hH _ _))).trans ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end KAWA
