module

public import LeanGeometry.Ilmanen1995.PlaneGraphTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Directional trace oscillation for arbitrary codimension -/

namespace LeanGeometry.Ilmanen1995.PrescribedMode
open Set Function Metric Real
open scoped InnerProductSpace
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : P → E} {z x : P} {L b r : ℝ}

private theorem plane_point_dist (z : P) (s : ℝ) (hL : 0 < L) (r : ℝ) :
    ‖point z L r s - z‖ ≤ L * |r| := by
  have hn : ‖dir s‖ ≤ 1 := by
    simp only [dir, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_cos_le_one s) (abs_sin_le_one s)
  rw [point, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
  exact mul_le_of_le_one_right (by positivity) hn

private theorem plane_graph_drift (hL : 0 < L) (hb : 0 < b)
    (hF : ContDiffOn ℝ 2 F (ball z L))
    (hH : ∀ y ∈ ball z L, L * ‖D (D F) y‖ ≤ 8*b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hx : ‖x-z‖ ≤ L*r) :
    ‖D F x - D F z‖ ≤ 8*b*r ∧
      L * ‖(F x - D F x x) - (F z - D F z z)‖ ≤ b*r / 64 := by
  have hx' : x ∈ ball z L := by
    rw [mem_ball, dist_eq_norm]
    exact hx.trans_lt (mul_lt_of_lt_one_right hL hr.2)
  have hc (y) (hy : y ∈ ball z L) := hF.contDiffAt (isOpen_ball.mem_nhds hy)
  have hgrad (y) (hy : y ∈ ball z L) : ‖D F y - D F z‖ ≤ 8*b/L * ‖y-z‖ := by
    apply (convex_ball z L).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ ((hc v hv).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) _ (mem_ball_self hL) hy
    intro v hv
    rw [le_div_iff₀ hL, mul_comm]
    exact hH v hv
  have hs : ‖D F x - D F z‖ ≤ 8*b*r :=
    (hgrad x hx').trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq
      (by field_simp))
  refine ⟨hs,?_⟩
  let g (y : P) := F y - D F z y
  have hd (y) (hy : y ∈ ball z L) : HasFDerivAt g (D F y - D F z) y :=
    ((hc y hy).differentiableAt (by norm_num)).hasFDerivAt.sub (D F z).hasFDerivAt
  have hG : ‖g x - g z‖ ≤ 8*b * ‖x-z‖ := by
    apply (convex_ball z L).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hd y hy).differentiableAt) _ (mem_ball_self hL) hx'
    intro y hy
    rw [(hd y hy).fderiv]
    refine (hgrad y hy).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)
      (by positivity)
  have hL' : L^2 ≤ 1/1024 := by linarith [mul_nonneg hL.le (norm_nonneg z)]
  have hX : ‖x‖ ≤ L + ‖z‖ := by
    linarith [norm_le_norm_sub_add x z, mul_le_of_le_one_right hL.le hr.2.le]
  have ht := hr.1
  rw [show (F x - D F x x) - (F z - D F z z) = (g x - g z) - (D F x - D F z) x by
    rw [sub_apply]; unfold g; abel]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (hG.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
    (((D F x - D F z).le_opNorm x).trans (mul_le_mul hs hX (norm_nonneg _) (by positivity))))) hL.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ b*r),
    mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ b*r)]

variable [FiniteDimensional ℝ E] {e : Fin 2 → E}

/-- The directional trace is exactly the scalar drift at a horizontal point. -/
public theorem plane_graph_center_trace (hL : 0 < L)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (2*L))) (hz : D F z = planeLift e)
    {n : E} (hn : ‖n‖ = 1) :
    traceH ((innerSL ℝ n) ∘ F) z + ⟪n,F z - D F z z⟫_ℝ / 2 = 0 := by
  have he := hF.directional_trace_error isOpen_ball (mem_ball_self (by positivity)) hn
  simpa only [show D F z - planeLift e = 0 from sub_eq_zero.mpr hz, norm_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, abs_nonpos_iff] using he

/-- Same slope and scale constants as the scalar graph estimate. -/
public theorem plane_graph_trace_oscillation (hL : 0 < L) (hb : 0 < b) (hcap : b ≤ 1/256)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (2*L))) (hz : D F z = planeLift e)
    (hH : ∀ y ∈ ball z L, L * ‖D (D F) y‖ ≤ 8*b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024) {n : E} (hn : ‖n‖ = 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    |L * (traceH ((innerSL ℝ n) ∘ F) (point z L r s) -
      traceH ((innerSL ℝ n) ∘ F) z)| ≤ b*r/32 := by
  let y := point z L r s
  have hsub : ball z L ⊆ ball z (2*L) := ball_subset_ball (by linarith)
  have hd : ‖y-z‖ ≤ L*r := by simpa only [abs_of_pos hr.1] using plane_point_dist z s hL r
  have hy : y ∈ ball z L := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (mul_lt_of_lt_one_right hL hr.2)
  obtain ⟨hs, hw⟩ := plane_graph_drift hL hb (hF.2.1.mono hsub) hH hsize hr hd
  have he := hF.directional_trace_error isOpen_ball (hsub hy) hn
  rw [← hz] at he
  have ht : ‖D F y - D F z‖ ≤ 1/32 := by
    linarith [mul_le_of_le_one_right hb.le hr.2.le]
  have hquad : L * (2 * ‖D F y - D F z‖^2 * ‖D (D F) y‖) ≤ b*r/64 := by
    have h₁ := mul_le_mul hs ht (norm_nonneg _) (by have := hr.1; positivity)
    have h₂ := mul_le_mul h₁ ((hH _ hy).trans (by linarith : 8*b ≤ 1/32))
      (by positivity) (by have := hr.1; positivity)
    linarith only [h₂]
  have hi := abs_real_inner_le_norm n ((F y - D F y y) - (F z - D F z z))
  rw [hn, one_mul, inner_sub_right] at hi
  have hI := (mul_le_mul_of_nonneg_left hi hL.le).trans hw
  have hJ := (mul_le_mul_of_nonneg_left he hL.le).trans hquad
  have hcenter := plane_graph_center_trace hL hF hz hn
  rw [← abs_of_pos hL, ← abs_mul, abs_le] at hI hJ
  rw [abs_le]
  constructor <;> linarith only [hI.1, hI.2, hJ.1, hJ.2, congrArg (L * ·) hcenter,
    mul_nonneg hb.le hr.1.le]

end LeanGeometry.Ilmanen1995.PrescribedMode
