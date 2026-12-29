module

import LeanGeometry.KahlerRicciFlow.CurvatureContractionBound
import LeanGeometry.KahlerRicciFlow.CalabiConnection
import Mathlib.Util.AssertNoSorry

open KAWA Matrix
open scoped Matrix.Norms.Elementwise

assert_no_sorry KAWA.exists_curvature_contraction_bound

variable (n : ℕ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example {M : ℝ} (hM : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (G Q : Mat) (F : Fin n → Fin n → Fin n → Mat)
      (R : Fin n → Fin n → Mat) (D : Fin n → Mat) (s : ℝ),
      ‖G‖ ≤ M → ‖Q‖ ≤ M → ‖F‖ ≤ M → ‖R‖ ≤ M → 1 ≤ s → ‖D‖ ≤ M * s →
      let B := fun k ↦ ∑ a, ∑ l, Q a l •
        (F a k l + D a * R k l - R k l * D a - ∑ i, D a i k • R i l)
      (calabiContraction Q Q G B B).re ≤ A * s ^ 2 :=
  exists_curvature_contraction_bound n hM

-- The sign of the residual disappears in its squared norm. One
-- coefficient works for every metric and connection difference in range.
example {M : ℝ} (hM : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (G : Mat) (F : Fin n → Fin n → Fin n → Mat)
      (R : Fin n → Fin n → Mat) (D : Fin n → Mat) (S : ℝ),
      ‖G‖ ≤ M → ‖G⁻¹‖ ≤ M → ‖F‖ ≤ M → ‖R‖ ≤ M → 0 ≤ S → ‖D‖ ≤ M * Real.sqrt (1 + S) →
      let B := fun k ↦ ∑ a, ∑ l, G⁻¹ a l •
        (F a k l + D a * R k l - R k l * D a - ∑ i, D a i k • R i l)
      connectionSquare G (-B) ≤ A * (1 + S) := by
  obtain ⟨A,hA,h⟩ := exists_curvature_contraction_bound n hM
  refine ⟨A,hA,?_⟩
  intro G F R D S hG hQ hF hR hS hD B
  have hs := le_add_of_nonneg_right (a := (1 : ℝ)) hS
  have he := h G G⁻¹ F R D (Real.sqrt (1 + S)) hG hQ hF hR (Real.one_le_sqrt.mpr hs) hD
  rw [Real.sq_sqrt (zero_le_one.trans hs)] at he
  simp only [connectionSquare, Pi.neg_apply, Matrix.conjTranspose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]
  exact he
