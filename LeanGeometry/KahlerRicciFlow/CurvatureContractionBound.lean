module

public import LeanGeometry.KahlerRicciFlow.CalabiTime
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound for the background curvature contraction

In the Calabi estimate for Tosatti, Theorem 3.11, a change of connection
adds three terms linear in the connection difference to the background
covariant derivative of curvature. We bound their contraction in the
entrywise norm and then estimate the quadratic contraction in the energy.
The bounds depend only on the dimension and a common bound on the fixed
coefficients, independently of the size parameter for the difference.
-/

public section
namespace KAWA
open Matrix
open scoped Matrix.Norms.Elementwise
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem matrix_product_le {U W : Mat} {u w : ℝ}
    (hU : ‖U‖ ≤ u) (hW : ‖W‖ ≤ w) : ‖U * W‖ ≤ n * (u * w) :=
  (mul_bound _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hU hW (norm_nonneg _) ((norm_nonneg _).trans hU)) (Nat.cast_nonneg _))

private theorem trace_le_of_bound {G : Mat} {u : ℝ} (h : ‖G‖ ≤ u) :
    ‖G.trace‖ ≤ n * u := by
  rw [Matrix.trace]
  exact sum_bound fun _ ↦ (Matrix.norm_apply_le_norm G).trans h

private theorem calabi_square_le {G Q : Mat} {B : Fin n → Mat} {M P : ℝ}
    (hG : ‖G‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hB : ∀ k, ‖B k‖ ≤ P) :
    (calabiContraction Q Q G B B).re ≤ (n : ℝ) ^ 6 * M ^ 3 * P ^ 2 := by
  have hm := (norm_nonneg _).trans hQ
  have ht (k l : Fin n) :
      ‖(Q * ((B l)ᴴ * G * B k)).trace‖ ≤
        n * (n * (M * (n * (n * (P * M) * P)))) := by
    have hc : ‖(B l)ᴴ‖ ≤ P := by rw [Matrix.norm_conjTranspose]; exact hB l
    exact trace_le_of_bound (matrix_product_le hQ
      (matrix_product_le (matrix_product_le hc hG) (hB k)))
  have hb : ‖calabiContraction Q Q G B B‖ ≤
      n * (n * (M * (n * (n * (M * (n * (n * (P * M) * P))))))) := by
    unfold calabiContraction
    refine sum_bound fun k ↦ sum_bound fun l ↦ ?_
    rw [norm_mul]
    exact mul_le_mul ((Matrix.norm_apply_le_norm Q).trans hQ) (ht k l) (norm_nonneg _) hm
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb.trans ?_))
  exact le_of_eq (by ring)

private theorem background_change_le {F : Fin n → Fin n → Fin n → Mat}
    {R : Fin n → Fin n → Mat} {D : Fin n → Mat} {M s : ℝ}
    (hF : ‖F‖ ≤ M) (hR : ‖R‖ ≤ M) (hs : 1 ≤ s) (hD : ‖D‖ ≤ M * s)
    (a k l : Fin n) :
    ‖F a k l + D a * R k l - R k l * D a - ∑ i, D a i k • R i l‖ ≤
      (M + 3 * n * M ^ 2) * s := by
  have hm := (norm_nonneg _).trans hR
  have hf : ‖F a k l‖ ≤ M * s :=
    (norm_le_pi_norm (F a k) l).trans ((norm_le_pi_norm (F a) k).trans
      ((norm_le_pi_norm F a).trans (hF.trans (le_mul_of_one_le_right hm hs))))
  have hr (i : Fin n) : ‖R i l‖ ≤ M :=
    (norm_le_pi_norm (R i) l).trans ((norm_le_pi_norm R i).trans hR)
  have hd : ‖D a‖ ≤ M * s := (norm_le_pi_norm D a).trans hD
  have hi : ‖∑ i, D a i k • R i l‖ ≤ n * (M * s * M) := by
    refine sum_bound fun i ↦ ?_
    rw [norm_smul]
    exact mul_le_mul ((Matrix.norm_apply_le_norm (D a)).trans hd) (hr i)
      (norm_nonneg _) ((norm_nonneg _).trans hd)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hf (matrix_product_le hd (hr k))))
      (matrix_product_le (hr k) hd))) hi).trans ?_)
  exact le_of_eq (by ring)

variable (n)

/-- Uniform quadratic growth in the size of the connection difference.
For the geometric application use the inverse metric for Q, the background
covariant derivative of curvature for F, and the square root of 1 + S for s.
Only the common entrywise bound and the dimension determine A. -/
theorem exists_curvature_contraction_bound {M : ℝ} (hM : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (G Q : Mat) (F : Fin n → Fin n → Fin n → Mat)
      (R : Fin n → Fin n → Mat) (D : Fin n → Mat) (s : ℝ),
      ‖G‖ ≤ M → ‖Q‖ ≤ M → ‖F‖ ≤ M → ‖R‖ ≤ M → 1 ≤ s → ‖D‖ ≤ M * s →
      let B := fun k ↦ ∑ a, ∑ l, Q a l •
        (F a k l + D a * R k l - R k l * D a - ∑ i, D a i k • R i l)
      (calabiContraction Q Q G B B).re ≤ A * s ^ 2 := by
  let C := (n : ℝ) * (n * (M * (M + 3 * n * M ^ 2)))
  refine ⟨1 + (n : ℝ) ^ 6 * M ^ 3 * C ^ 2, by positivity, ?_⟩
  intro G Q F R D s hG hQ hF hR hs hD B
  have hB (k : Fin n) : ‖B k‖ ≤ C * s := by
    have he : C * s = n * (n * (M * ((M + 3 * n * M ^ 2) * s))) := by
      unfold C
      ring
    rw [he]
    unfold B
    refine sum_bound fun a ↦ sum_bound fun l ↦ ?_
    rw [norm_smul]
    exact mul_le_mul ((Matrix.norm_apply_le_norm Q).trans hQ)
      (background_change_le hF hR hs hD a k l) (norm_nonneg _) hM.le
  refine (calabi_square_le hG hQ hB).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end KAWA
