module

import LeanGeometry.KahlerRicciFlow.CalabiVariation
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Abel

namespace KAWA
open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

assert_no_sorry KAWA.calabiPair_variation

example (G : Mat) (hG : G.PosDef) (R : Mat) (D : Tns) :
    let Q := G⁻¹
    let q := Q * R * Q
    fderiv ℝ calabiPair G (-R) (fun k ↦ G * D k) (fun k ↦ G * D k) +
      calabiPair G (fun k ↦ -R * D k) (fun k ↦ G * D k) +
      calabiPair G (fun k ↦ G * D k) (fun k ↦ -R * D k) =
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R) D D).re :=
  calabiPair_variation G hG R D

-- Include a varying connection to recover all five terms of the time derivative.
example (G : Mat) (hG : G.PosDef) (R : Mat) (D d : Tns) :
    let Q := G⁻¹
    let q := Q * R * Q
    let A := fun k ↦ G * D k
    let a := fun k ↦ -R * D k + G * d k
    fderiv ℝ calabiPair G (-R) A A + calabiPair G a A + calabiPair G A a =
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re := by
  intro Q q A a
  have h (E F : Tns) : calabiPair G (fun k ↦ G * E k) (fun k ↦ G * F k) =
      (calabiContraction Q Q G F E).re := by
    rw [calabiPair_apply]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [conjTranspose_mul, hG.isHermitian.eq, Matrix.mul_assoc _ G⁻¹,
      Matrix.nonsing_inv_mul_cancel_left G _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]
  let b : Tns := fun k ↦ -R * D k
  let c : Tns := fun k ↦ G * d k
  have h₁ : calabiPair G a A = calabiPair G b A + calabiPair G c A := by
    exact congrArg (fun L ↦ L A) (map_add (calabiPair G) b c)
  have h₂ : calabiPair G A a = calabiPair G A b + calabiPair G A c := map_add _ b c
  rw [h₁, h₂, Complex.add_re, Complex.add_re, ← h D d, ← h d D,
    ← calabiPair_variation G hG R D]
  unfold A b c
  abel

end KAWA
