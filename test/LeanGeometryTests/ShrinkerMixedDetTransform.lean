module

import LeanGeometry.Geometry.Kahler.MixedDetTransform
import Mathlib.Util.AssertNoSorry

/-! # Frame invariance after dividing by the metric determinant -/

open LeanGeometry.Kahler Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example (A : Fin n → Mat) (C D : Mat) :
    mixedDet (fun i ↦ C * A i * D) = C.det * D.det * mixedDet A :=
  mixedDet_mul_mul A C D

example (A : Fin n → Mat) (G B : Mat) (hB : B.det ≠ 0) :
    mixedDet (fun i ↦ Bᴴ * A i * B) / (Bᴴ * G * B).det = mixedDet A / G.det := by
  have hn : (Complex.normSq B.det : ℂ) ≠ 0 := by simpa using hB
  have hdet : (Bᴴ * G * B).det = (Complex.normSq B.det : ℂ) * G.det := by
    rw [det_mul, det_mul, det_conjTranspose, Complex.normSq_eq_conj_mul_self, mul_right_comm]
    rfl
  rw [mixedDet_conjTranspose_mul_mul, hdet, mul_div_mul_left _ _ hn]

assert_no_sorry LeanGeometry.Kahler.mixedDet_mul_mul
assert_no_sorry LeanGeometry.Kahler.mixedDet_conjTranspose_mul_mul
