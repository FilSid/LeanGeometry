module

import LeanGeometry.KahlerRicciFlow.KatoFrame
import LeanGeometry.Geometry.Kahler.MetricLogDerivative
import Mathlib.Util.AssertNoSorry

open KAWA Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

example {G : V → M} {A : V → Fin n → M} {z : V}
    (hG : DifferentiableAt ℝ G z) (hA : DifferentiableAt ℝ A z)
    (hp : (G z).PosDef) (hflat : fderiv ℝ G z = 0) :
    fderiv ℝ (fun y ↦ (traceTensorSquare (G y) (G y) (A y)).re) z =
      fderiv ℝ (fun y ↦ (traceTensorSquare (G z) (G z) (A y)).re) z :=
  fderiv_traceTensorSquare_eq_of_flat_jet hG hA hp hflat

example {G J : V → M} {z : V} (hG : DifferentiableAt ℝ G z)
    (hJ : DifferentiableAt ℝ J z) (hj : J z = 1)
    (h : ∀ v, (fderiv ℝ J z v)ᴴ * G z + fderiv ℝ G z v + G z * fderiv ℝ J z v = 0) :
    fderiv ℝ (fun y ↦ (J y)ᴴ * G y * J y) z = 0 :=
  fderiv_frame_eq_zero hG hJ hj h

-- The same tensor family can be differentiated with a frozen metric
-- after a nonconstant frame change. The input metric need not be stationary.
example {G J : V → M} {A : V → Fin n → M} {z : V}
    (hG : DifferentiableAt ℝ G z) (hA : DifferentiableAt ℝ A z)
    (hp : (G z).PosDef) (hJ : DifferentiableAt ℝ J z) (hj : J z = 1)
    (h : ∀ v, (fderiv ℝ J z v)ᴴ * G z + fderiv ℝ G z v + G z * fderiv ℝ J z v = 0) :
    let W := fun y ↦ (J y)ᴴ * G y * J y
    fderiv ℝ (fun y ↦ (traceTensorSquare (W y) (W y) (A y)).re) z =
      fderiv ℝ (fun y ↦ (traceTensorSquare (G z) (G z) (A y)).re) z := by
  intro W
  have hw : W z = G z := by simp [W, hj]
  have hstar : DifferentiableAt ℝ (fun y ↦ (J y)ᴴ) z :=
    (starL ℝ).toContinuousLinearMap.differentiableAt.comp z hJ
  have hw' : DifferentiableAt ℝ W z :=
    differentiableAt_matrix_mul (differentiableAt_matrix_mul hstar hG) hJ
  rw [fderiv_traceTensorSquare_eq_of_flat_jet hw' hA (by rwa [hw])
    (fderiv_frame_eq_zero hG hJ hj h), hw]

assert_no_sorry KAWA.fderiv_frame_eq_zero
assert_no_sorry KAWA.fderiv_traceTensorSquare_eq_of_flat_jet
