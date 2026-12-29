module

import LeanGeometry.Geometry.Complex.FrameHessian
import Mathlib.Util.AssertNoSorry

open KAWA Complex Matrix
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

example {H : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hH : ContDiffAt ℝ 2 H z)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    (∑ a : Fin n, (4 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ H) z (fun i ↦ P i a) (fun i ↦ P i a) +
       fderiv ℝ (fderiv ℝ H) z (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))) =
      ∑ k, ∑ l, (P * Pᴴ) k l •
        wirtingerBar (fun y ↦ wirtinger H y (Pi.single k 1)) z (Pi.single l 1) :=
  sum_frame_hessian_eq_wirtingerBar hH P

-- Apply the mixed derivative identity to a matrix field in a frame
-- whose Gram matrix is the inverse of the metric at the point.
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example {G : (Fin n → ℂ) → Mat} {z : Fin n → ℂ} (hG : ContDiffAt ℝ 2 G z)
    {P : Mat} (hP : (G z)⁻¹ = P * Pᴴ) :
    (∑ a : Fin n, (4 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ G) z (fun i ↦ P i a) (fun i ↦ P i a) +
       fderiv ℝ (fderiv ℝ G) z (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))) =
      ∑ k, ∑ l, (G z)⁻¹ k l •
        wirtingerBar (fun y ↦ wirtinger G y (Pi.single k 1)) z (Pi.single l 1) := by
  rw [hP]
  exact sum_frame_hessian_eq_wirtingerBar hG P

assert_no_sorry KAWA.sum_frame_hessian_eq_wirtingerBar
