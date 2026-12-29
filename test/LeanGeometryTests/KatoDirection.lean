module

import LeanGeometry.KahlerRicciFlow.KatoDirection
import Mathlib.Util.AssertNoSorry

open KAWA
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
variable {G : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}

example (hG : G.PosDef) {B : V → Fin n → Mat} (hB : DifferentiableAt ℝ B z) (v : V) :
    (fderiv ℝ (fun y ↦ (traceTensorSquare G G (B y)).re) z v)^2 ≤
      4 * (traceTensorSquare G G (B z)).re * (traceTensorSquare G G (fderiv ℝ B z v)).re :=
  sq_deriv_traceTensorSquare_le hG hB v

-- Simultaneous application to a real vector and its rotation in the
-- complex tangent space, as required to control a Wirtinger derivative.
example (hG : G.PosDef) {B : V → Fin n → Mat} (hB : DifferentiableAt ℝ B z) (v : V) :
    let S := fun y ↦ (traceTensorSquare G G (B y)).re
    let H := fun d ↦ (traceTensorSquare G G (fderiv ℝ B z d)).re
    (fderiv ℝ S z v)^2 + (fderiv ℝ S z (Complex.I • v))^2 ≤
      4 * S z * (H v + H (Complex.I • v)) := by
  intro S H
  rw [mul_add]
  exact add_le_add (sq_deriv_traceTensorSquare_le hG hB v)
    (sq_deriv_traceTensorSquare_le hG hB (Complex.I • v))

assert_no_sorry KAWA.sq_deriv_traceTensorSquare_le
