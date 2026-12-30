module

public import LeanGeometry.Geometry.Kahler.PositiveForms
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The pointwise metric of a circle reduction

In the straightened coordinates of Sun–Zhang (3.5) and (3.8) the orbit
direction is the real first basis vector. Eliminate that complex line
from the Hermitian matrix, with antiholomorphic rows as in KAWA. The
Schur complement represents the two-form on any lift tangent to the level.
-/

public section
noncomputable section
namespace LeanGeometry.Kahler

open Matrix Complex KAWA
open scoped ComplexOrder

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
local notation "η" => (Pi.single 0 1 : W)

/-- Schur complement of the first complex coordinate. -/
@[expose] def circleReductionMatrix (G : Mat) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0

/-- Lift into the Hermitian orthogonal complement of the orbit line. -/
@[expose] def circleHorizontalLift (G : Mat) : V →L[ℂ] W :=
  ContinuousLinearMap.finCons (M := fun _ : Fin (m + 1) ↦ ℂ)
    (∑ j : Fin m, (ContinuousLinearMap.proj j).smulRight (-G 0 j.succ / G 0 0))
    (ContinuousLinearMap.id ℂ V)

private theorem horizontal_succ (G : Mat) (v : V) (i : Fin m) :
    circleHorizontalLift G v i.succ = v i := by
  change (Fin.cons (α := fun _ ↦ ℂ) (circleHorizontalLift G v 0) v) i.succ = _
  rw [Fin.cons_succ]

private theorem horizontal_zero (G : Mat) (v : V) :
    circleHorizontalLift G v 0 = -(∑ j : Fin m, G 0 j.succ * v j) / G 0 0 := by
  let A : V →L[ℂ] ℂ :=
    ∑ j : Fin m, (ContinuousLinearMap.proj j).smulRight (-G 0 j.succ / G 0 0)
  change (Fin.cons (α := fun _ ↦ ℂ) (A v) v) 0 = _
  rw [Fin.cons_zero, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem mulVec_horizontal (G : Mat) (hG : G.PosDef) (v : V) :
    G *ᵥ circleHorizontalLift G v = Matrix.vecCons 0 (circleReductionMatrix G *ᵥ v) := by
  have h : G 0 0 ≠ 0 := hG.diag_pos.ne'
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, horizontal_succ, horizontal_zero,
      cons_val_zero]
    field_simp
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, horizontal_succ, horizontal_zero,
      cons_val_succ, circleReductionMatrix, Matrix.of_apply]
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem pair_horizontal_right (G : Mat) (hG : G.PosDef) (x : W) (v : V) :
    star x ⬝ᵥ (G *ᵥ circleHorizontalLift G v) =
      star (fun i : Fin m ↦ x i.succ) ⬝ᵥ (circleReductionMatrix G *ᵥ v) := by
  rw [mulVec_horizontal G hG, dotProduct_cons, mul_zero, zero_add]
  rfl

/-- The complex-linear lift has the given transverse coordinates and is
orthogonal to the orbit line. It induces the Schur complement pairing. -/
theorem circleHorizontalLift_spec (G : Mat) (hG : G.PosDef) :
    (∀ v i, circleHorizontalLift G v i.succ = v i) ∧
    (∀ v, star η ⬝ᵥ (G *ᵥ circleHorizontalLift G v) = 0) ∧
    (∀ u v, star (circleHorizontalLift G u) ⬝ᵥ (G *ᵥ circleHorizontalLift G v) =
      star u ⬝ᵥ (circleReductionMatrix G *ᵥ v)) := by
  refine ⟨horizontal_succ G, fun v ↦ ?_, fun u v ↦ ?_⟩
  · rw [Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_horizontal G hG,
      cons_val_zero]
  · simp only [pair_horizontal_right G hG, horizontal_succ]

/-- Positivity of the reduced Hermitian matrix, including a zero-dimensional base. -/
theorem circleReductionMatrix_posDef (G : Mat) (hG : G.PosDef) :
    (circleReductionMatrix G).PosDef := by
  have hS : (circleReductionMatrix G).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, circleReductionMatrix, Matrix.of_apply, star_sub,
      star_div₀, star_mul, hG.isHermitian.apply]
  refine PosDef.of_dotProduct_mulVec_pos hS fun v hv ↦ ?_
  rw [← (circleHorizontalLift_spec G hG).2.2]
  refine hG.dotProduct_mulVec_pos fun he ↦ hv (funext fun i ↦ ?_)
  exact (horizontal_succ G v i).symm.trans (congrFun he i.succ)

/-- The complex determinant factors by the coefficient of the orbit coordinate. -/
theorem det_eq_mul_circleReductionMatrix_det (G : Mat) (h : G 0 0 ≠ 0) :
    G.det = G 0 0 * (circleReductionMatrix G).det := by
  let c : Fin (m + 1) → ℂ := fun i ↦ if i = 0 then 0 else -G i 0 / G 0 0
  let B : Mat := Matrix.of fun i j ↦ G i j + c i * G 0 j
  have hd : B.det = G.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ ↦ rfl)
  have hfirst (i : Fin m) : B i.succ 0 = 0 := by
    simp only [B, of_apply, c, Fin.succ_ne_zero, ite_false, div_mul_cancel₀ _ h, add_neg_cancel]
  have hsub : B.submatrix Fin.succ Fin.succ = circleReductionMatrix G := by
    ext i j
    simp only [B, submatrix_apply, of_apply, c, Fin.succ_ne_zero, ite_false, circleReductionMatrix]
    ring
  have h00 : B 0 0 = G 0 0 := by simp [B, c]
  rw [← hd, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hfirst, h00, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul]
  rw [← hsub]
  rfl


/-- Every vector splits into a horizontal lift and its Hermitian projection
onto the complex orbit line. -/
theorem eq_circleHorizontalLift_add (G : Mat) (hG : G.PosDef) (x : W) :
    x = circleHorizontalLift G (fun i : Fin m ↦ x i.succ) + ((G *ᵥ x) 0 / G 0 0) • η := by
  let v : V := fun i ↦ x i.succ
  let a := x 0 - circleHorizontalLift G v 0
  have hx : x = circleHorizontalLift G v + a • η := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [a]
    · simp [horizontal_succ, v]
  have h : (G *ᵥ x) 0 = a * G 0 0 := by
    calc
      _ = (G *ᵥ (circleHorizontalLift G v + a • η)) 0 := congrArg (fun y ↦ (G *ᵥ y) 0) hx
      _ = _ := by
        rw [mulVec_add, mulVec_smul, mulVec_horizontal G hG, mulVec_single_one]
        simp
  rw [h, mul_div_cancel_right₀ _ hG.diag_pos.ne']
  exact hx

private theorem pairing_split (G : Mat) (hG : G.PosDef) (x y : W) :
    star x ⬝ᵥ (G *ᵥ y) =
      star (fun i : Fin m ↦ x i.succ) ⬝ᵥ
        (circleReductionMatrix G *ᵥ (fun i : Fin m ↦ y i.succ)) +
      ((G *ᵥ y) 0 / G 0 0) * star ((G *ᵥ x) 0) := by
  have hstar : star x ⬝ᵥ (G *ᵥ η) = star ((G *ᵥ x) 0) := by
    rw [← star_hermitian_pairing hG.isHermitian η x, Pi.star_single, star_one,
      single_dotProduct, one_mul]
  conv_lhs => rw [eq_circleHorizontalLift_add G hG y]
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hstar,
    pair_horizontal_right G hG, smul_eq_mul]

variable (w : (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
  (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hG : G.PosDef)
  (hw : ∀ u v : (Fin (m + 1) → ℂ), w ![u,v] = 2 * (star u ⬝ᵥ (G *ᵥ v)).im)

include hw in
private theorem orbit_pair_I (x : W) : w ![η,I • x] = 2 * ((G *ᵥ x) 0).re := by
  rw [hw, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im, Pi.star_single, star_one,
    single_dotProduct, one_mul]

include hw in
/-- In KAWA coordinates the squared norm of the generator is twice
the real diagonal coefficient. -/
theorem circleReduction_orbit_norm : w ![η,I • η] = 2 * (G 0 0).re := by
  rw [orbit_pair_I w G hw, mulVec_single_one]
  rfl


include hw hG in
/-- Sun–Zhang (3.5) pointwise. Here `dz = -ιη w` and the connection
is `Θ x = w(η,Ix) / w(η,Iη)`. The remaining term depends only on the
transverse components. -/
theorem circleReduction_decomposition (x y : W) :
    w ![x,y] =
      -w ![η,x] * (w ![η,I • y] / w ![η,I • η]) -
      -w ![η,y] * (w ![η,I • x] / w ![η,I • η]) +
      2 * (star (fun i : Fin m ↦ x i.succ) ⬝ᵥ
        (circleReductionMatrix G *ᵥ (fun i : Fin m ↦ y i.succ))).im := by
  have hd := Complex.pos_iff.mp (hG.diag_pos (i := 0))
  have hr : G 0 0 = ((G 0 0).re : ℂ) := by
    exact Complex.ext rfl (by rw [ofReal_im, hd.2])
  rw [circleReduction_orbit_norm w G hw, orbit_pair_I w G hw, orbit_pair_I w G hw,
    hw, hw, hw, pairing_split G hG, hr]
  simp only [Pi.star_single, star_one, single_dotProduct, one_mul, add_im, mul_im,
    Complex.star_def, conj_re, conj_im, div_ofReal_im, div_ofReal_re, ofReal_re]
  have h := hd.1.ne'
  field_simp
  ring


include hw hG in
/-- Any real-linear lift tangent to the moment level gives the same
positive (1,1) form. Its matrix is the horizontal Hermitian matrix, and
the last two identities give the density factor in Sun–Zhang (3.8). -/
theorem circleReduction_metric (σ : V →L[ℝ] W) (hσ : ∀ v (i : Fin m), σ v i.succ = v i)
    (ht : ∀ v, w ![η,σ v] = 0) :
    (circleReductionMatrix G).PosDef ∧
    (∀ u v, w ![σ u,σ v] = 2 * (star u ⬝ᵥ (circleReductionMatrix G *ᵥ v)).im) ∧
    (∀ v, v ≠ 0 → 0 < w ![σ v,σ (I • v)]) ∧
    w ![η,I • η] = 2 * (G 0 0).re ∧
    G.det = G 0 0 * (circleReductionMatrix G).det := by
  have hS := circleReductionMatrix_posDef G hG
  have he (u v : V) : w ![σ u,σ v] = 2 * (star u ⬝ᵥ (circleReductionMatrix G *ᵥ v)).im := by
    simpa only [ht, neg_zero, zero_mul, sub_zero, zero_add, hσ] using
      circleReduction_decomposition w G hG hw (σ u) (σ v)
  refine ⟨hS, he, fun v hv ↦ ?_, circleReduction_orbit_norm w G hw,
    det_eq_mul_circleReductionMatrix_det G hG.diag_pos.ne'⟩
  rw [he, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]
  exact mul_pos zero_lt_two (Complex.pos_iff.mp (hS.dotProduct_mulVec_pos hv)).1

end LeanGeometry.Kahler
