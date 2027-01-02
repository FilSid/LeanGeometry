module

public import LeanGeometry.Ilmanen1995.PlaneGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic error of the inverse Gram trace

The maximum norm on the two-dimensional domain controls the sum of
the squared column lengths, by using both diagonals of the unit square.
-/

namespace LeanGeometry.Ilmanen1995
open Set
open scoped InnerProductSpace Matrix
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)
local notation "frame" => (![e₁, e₂] : Fin 2 → P)

private theorem inverse_trace_error (G : Matrix (Fin 2) (Fin 2) ℝ)
    (a d c : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : c^2 ≤ a*d)
    (h₀ : G 0 0 = 1+a) (h₁ : G 1 1 = 1+d) (h₂ : G 0 1 = c) (h₃ : G 1 0 = c)
    (H : Fin 2 → Fin 2 → ℝ) {K : ℝ} (hK : ∀ i j, |H i j| ≤ K) :
    |H 0 0 + H 1 1 - ∑ i, ∑ j, G⁻¹ i j * H i j| ≤ 2 * (a+d) * K := by
  have hk := (abs_nonneg _).trans (hK 0 0)
  have hdet : G.det = (1+a)*(1+d)-c*c := by rw [Matrix.det_fin_two, h₀, h₁, h₂, h₃]
  have hD : 1+a+d ≤ G.det := by nlinarith only [hdet,hc]
  have hp : 0 < G.det := by linarith
  have hA : |1-G⁻¹ 0 0| ≤ a := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    change |1-G.det⁻¹ * G 1 1| ≤ a
    rw [h₁, inv_mul_eq_div, one_sub_div hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith), div_le_iff₀ hp]
    nlinarith only [hdet, mul_le_mul_of_nonneg_left hD ha, sq_nonneg a, sq_nonneg c]
  have hB : |1-G⁻¹ 1 1| ≤ d := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    change |1-G.det⁻¹ * G 0 0| ≤ d
    rw [h₀, inv_mul_eq_div, one_sub_div hp.ne', abs_div, abs_of_pos hp,
      abs_of_nonneg (by linarith), div_le_iff₀ hp]
    nlinarith only [hdet, mul_le_mul_of_nonneg_left hD hd, sq_nonneg d, sq_nonneg c]
  have hC : |G⁻¹ 0 1| ≤ |c| := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    change |G.det⁻¹ * (-G 0 1)| ≤ |c|
    rw [h₂, inv_mul_eq_div, abs_div, abs_neg, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hE : G⁻¹ 1 0 = G⁻¹ 0 1 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    change G.det⁻¹ * (-G 1 0) = G.det⁻¹ * (-G 0 1)
    rw [h₃, h₂]
  have hcd : 2 * |c| ≤ a+d := by
    nlinarith only [sq_nonneg (a-d), hc, sq_abs c, abs_nonneg c, ha, hd]
  simp only [Fin.sum_univ_two, hE]
  rw [show H 0 0 + H 1 1 - (G⁻¹ 0 0 * H 0 0 + G⁻¹ 0 1 * H 0 1 +
      (G⁻¹ 0 1 * H 1 0 + G⁻¹ 1 1 * H 1 1)) =
        ((1-G⁻¹ 0 0) * H 0 0 + (1-G⁻¹ 1 1) * H 1 1) -
          (G⁻¹ 0 1 * H 0 1 + G⁻¹ 0 1 * H 1 0) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le ..) (abs_add_le ..)).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul hA (hK 0 0) (abs_nonneg _) ha)
    (mul_le_mul hB (hK 1 1) (abs_nonneg _) hd))
    (add_le_add (mul_le_mul hC (hK 0 1) (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hC (hK 1 0) (abs_nonneg _) (abs_nonneg _)))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hcd hk]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_columns_sq_le (A : P →L[ℝ] E) :
    ‖A e₁‖ ^ 2 + ‖A e₂‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h (x : P) (hx : ‖x‖ = 1) : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [hx,mul_one] using A.le_opNorm x) _
  have hp := h (e₁ + e₂) (by simp [Prod.norm_def])
  have hm := h (e₁ - e₂) (by simp [Prod.norm_def])
  rw [map_add] at hp
  rw [map_sub] at hm
  linarith only [hp,hm,parallelogram_law_with_norm ℝ (A e₁) (A e₂)]

variable [FiniteDimensional ℝ E]

/-- Trace in the induced metric differs from the planar trace by at most
twice the squared slope times the uniform entry bound. -/
public theorem IsPlaneShrinkerGraphOn.trace_error {e : Fin 2 → E} {F : P → E}
    {Ω : Set P} {x : P} (h : IsPlaneShrinkerGraphOn e F Ω) (ho : IsOpen Ω)
    (hx : x ∈ Ω) (H : Fin 2 → Fin 2 → ℝ) {K : ℝ} (hK : ∀ i j, |H i j| ≤ K) :
    |H 0 0 + H 1 1 -
      ∑ i, ∑ j, (Matrix.gram ℝ (fun l ↦ D F x (frame l)))⁻¹ i j * H i j| ≤
      2 * ‖D F x - planeLift e‖^2 * K := by
  let A := D F x - planeLift e
  let G := Matrix.gram ℝ (fun l ↦ D F x (frame l))
  have hc (v) : planeCoords e (A v) = 0 := by
    simp only [A, sub_apply, map_sub, h.planeCoords_fderiv ho hx, planeCoords_planeLift h.1, sub_self]
  have hc₀ (v) : ⟪e 0, A v⟫_ℝ = 0 := congrArg Prod.fst (hc v)
  have hc₁ (v) : ⟪e 1, A v⟫_ℝ = 0 := congrArg Prod.snd (hc v)
  have he (i : Fin 2) : D F x (frame i) = A (frame i) + e i := by
    simp [A, planeLift_frame]
  have g₀ : G 0 0 = 1 + ‖A e₁‖^2 := by
    simp [G, Matrix.gram_apply, he, norm_add_sq_real, real_inner_comm (e 0), hc₀, h.1.norm_eq_one]
    ring
  have g₁ : G 1 1 = 1 + ‖A e₂‖^2 := by
    simp [G, Matrix.gram_apply, he, norm_add_sq_real, real_inner_comm (e 1), hc₁, h.1.norm_eq_one]
    ring
  have g₂ : G 0 1 = ⟪A e₁, A e₂⟫_ℝ := by
    simp [G, Matrix.gram_apply, he, inner_add_left, inner_add_right, hc₀, hc₁,
      real_inner_comm (e 1) (A e₁), orthonormal_iff_ite.mp h.1]
  have g₃ : G 1 0 = ⟪A e₁, A e₂⟫_ℝ := (real_inner_comm _ _).trans g₂
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (A e₁) (A e₂)) 2
  rw [sq_abs, mul_pow] at hcs
  exact (inverse_trace_error G _ _ _ (sq_nonneg _) (sq_nonneg _) hcs g₀ g₁ g₂ g₃ H hK).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_columns_sq_le A)
      (by norm_num)) ((abs_nonneg _).trans (hK 0 0)))

end LeanGeometry.Ilmanen1995
