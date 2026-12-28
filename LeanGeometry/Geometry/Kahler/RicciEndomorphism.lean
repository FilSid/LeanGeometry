module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Geometry.Kahler.MetricLogDerivative
import Mathlib.Tactic.Abel

/-! # Directional derivative of the Ricci endomorphism

For a positive form with matrix A and a second form with matrix B,
differentiate the equation A P = B. Under the two infinitesimal
pullback identities for a shrinking soliton and its invariant Ricci
form the result is a commutator plus a polynomial in P. This calculation
uses only derivatives at the given point.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem differentiableAt_inverse (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    DifferentiableAt ℝ (fun y ↦ (metricMatrix w e y)⁻¹) z := by
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  have hi := (metricMatrix_det_contDiffAt w e hz).inv (hw.posDef e hz).det_pos.ne'
  suffices h : ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y)⁻¹ i j) z from
    h.differentiableAt (by simp)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_apply]
  refine hi.mul ?_
  simp only [det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun k _ ↦ ?_)
  by_cases h : σ k = j
  · simp only [updateRow_apply, h, ite_true]
    exact contDiffAt_const
  simp only [updateRow_apply, ite_eq_right h]
  exact metricMatrix_entry_smooth w e hz (σ k) k

private theorem solve_variation {A B P dA dB dP J : M} {a : ℝ}
    (hi : IsUnit A.det) (hP : A * P = B) (hd : dA * P + A * dP = dB)
    (hA : dA + Jᴴ * A + A * J = (2 : ℝ) • (a • A - B))
    (hB : dB + Jᴴ * B + B * J = 0) :
    dP = J * P - P * J + (2 : ℝ) • (P ^ 2 - a • P) := by
  have he : dA * P + A * (J * P - P * J + (2 : ℝ) • (P ^ 2 - a • P)) = dB := by
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq hA), eq_sub_of_add_eq (eq_sub_of_add_eq hB)]
    simp only [sq, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
    rw [← Matrix.mul_assoc A P J, ← Matrix.mul_assoc A J P, ← Matrix.mul_assoc A P P,
      Matrix.mul_assoc Jᴴ A P, hP]
    rw [smul_sub, smul_sub]
    abel
  have hp := congrArg (A⁻¹ * ·) (add_left_cancel (hd.trans he.symm))
  rwa [Matrix.nonsing_inv_mul_cancel_left _ _ hi,
    Matrix.nonsing_inv_mul_cancel_left _ _ hi] at hp

/-- Infinitesimal evolution in the chart. Here `J` is the complex Jacobian
of the vector field and `v` is its value. The second closed form need
only satisfy the indicated infinitesimal invariance equation. -/
theorem ricciEndomorphism_variation (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) (J : M) (a : ℝ)
    (hA : fderiv ℝ (metricMatrix w e) z v + Jᴴ * metricMatrix w e z + metricMatrix w e z * J =
      (2 : ℝ) • (a • metricMatrix w e z - metricMatrix b e z))
    (hB : fderiv ℝ (metricMatrix b e) z v + Jᴴ * metricMatrix b e z + metricMatrix b e z * J = 0) :
    let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
    DifferentiableAt ℝ P z ∧
      fderiv ℝ P z v = J * P z - P z * J + (2 : ℝ) • (P z ^ 2 - a • P z) := by
  intro P
  have hP : DifferentiableAt ℝ P z := differentiableAt_matrix_mul
    (hw.differentiableAt_inverse e hz) ((metricMatrix_smooth b e hz).differentiableAt (by simp))
  have hi {y : V} (hy : y ∈ e.val.target) : IsUnit (metricMatrix w e y).det :=
    isUnit_iff_ne_zero.mpr (hw.posDef e hy).det_pos.ne'
  have he : (fun y ↦ metricMatrix w e y * P y) =ᶠ[𝓝 z] metricMatrix b e := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hi hy), Matrix.one_mul]
  refine ⟨hP, solve_variation (hi hz) he.eq_of_nhds ?_ hA hB⟩
  rw [← fderiv_matrix_mul_apply ((metricMatrix_smooth w e hz).differentiableAt (by simp)) hP,
    he.fderiv_eq]

end LeanGeometry.Kahler.IsPositiveForm
