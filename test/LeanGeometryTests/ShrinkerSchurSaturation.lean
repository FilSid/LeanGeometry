module

import LeanGeometry.Geometry.Kahler.SchurSaturation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Matrix Unitary
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

example {A H : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {D : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hD : D.PosDef) (hT : (fromBlocks H B Bᴴ D).PosDef)
    (hr : (fromBlocks (H - A) B Bᴴ D).PosSemidef)
    (hd : (fromBlocks H B Bᴴ D).det.re = D.det.re * A.det.re) :
    H - B * D⁻¹ * Bᴴ = A ∧ A.PosDef := by
  exact schur_eq_of_det_eq hA hD hT hr hd

assert_no_sorry LeanGeometry.Kahler.schur_eq_of_det_eq
