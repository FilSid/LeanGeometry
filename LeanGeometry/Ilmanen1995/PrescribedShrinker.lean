module

public import LeanGeometry.Ilmanen1995.PrescribedMode
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Tactic.LinearCombination

/-! # From the classical shrinker graph equation to a prescribed-radius curvature estimate

Analytic step for Ilmanen (1995), p. 23, (23). We use the graph PDE in the
*original* orthonormal coordinates, not the unmodified PDE for a recentered
graph. `L` is the physical test radius and `b` the dimensionless central
principal curvature (choose the first axis and normal accordingly).
The rough Hessian bound is the input expected from curvature point selection.
The quantitative improvement uses only the scaled position and annular energy.
-/

open Set Real Metric

noncomputable section
namespace LeanGeometry.Ilmanen1995.PrescribedMode

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)

variable {u : P → ℝ} {z x : P} {L b ε r : ℝ}

private theorem point_dist (z : P) (s : ℝ) (hL : 0 < L) (r : ℝ) :
    ‖point z L r s - z‖ ≤ L * |r| := by
  have hn : ‖dir s‖ ≤ 1 := by
    simp only [dir, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_cos_le_one s) (abs_sin_le_one s)
  rw [point, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
  exact mul_le_of_le_one_right (by positivity) hn

private theorem grad_height (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/256)
    (hu : ContDiffOn ℝ 2 u (ball z L)) (hz : D u z = 0)
    (hH : ∀ y ∈ ball z L, L * ‖D (D u) y‖ ≤ 8 * b)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hx : ‖x - z‖ ≤ L * r) :
    ‖D u x‖ ≤ 8 * b * r ∧ |u x - u z| ≤ 8 * b * r * L := by
  have hR : L ≤ quantitativeSigmaOfHess (32*b) * (4*L) := by
    have h : (1/4 : ℝ) ≤ quantitativeSigmaOfHess (32*b) := by
      apply le_min le_rfl
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right h hL.le]
  have hx' : x ∈ ball z L := by
    rw [mem_ball, dist_eq_norm]
    exact hx.trans_lt (mul_lt_of_lt_one_right hL hr.2)
  have hc : 0 < 32*b := by positivity
  have hH' : ∀ y ∈ ball z L, ‖D (D u) y‖ ≤ 32*b / (4*L) := by
    intro y hy
    rw [le_div_iff₀ (by positivity)]
    linarith [hH y hy]
  obtain ⟨hg, _, _, hv⟩ := quantitativeGraph_gradient_and_height_bounds
    (by positivity : 0 < 4*L) hc hR hu hz hH' x hx'
  constructor
  · apply hg.trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hx hb.le]
  · apply hv.trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hs := mul_le_mul hx (hx.trans (mul_le_of_le_one_right hL.le hr.2.le))
      (norm_nonneg _) (mul_nonneg hL.le hr.1.le)
    linarith [mul_le_mul_of_nonneg_left hs hb.le, mul_nonneg hb.le (sq_nonneg ‖x - z‖)]

private def turn (u : P → ℝ) (x : P) : P := (-D u x e₂, D u x e₁)

private theorem turn_le (u : P → ℝ) (x : P) : ‖turn u x‖ ≤ ‖D u x‖ := by
  have h1 : ‖e₁‖ = 1 := by simp [Prod.norm_def]
  have h2 : ‖e₂‖ = 1 := by simp [Prod.norm_def]
  rw [turn, Prod.norm_def, norm_neg]
  exact max_le (by simpa only [h2, mul_one] using (D u x).le_opNorm e₂)
    (by simpa only [h1, mul_one] using (D u x).le_opNorm e₁)

private theorem quad_bound {H : P →L[ℝ] P →L[ℝ] ℝ} {q : P} {a : ℝ}
    (hL : 0 < L) (hH : L * ‖H‖ ≤ 1/32) (hq : ‖q‖ ≤ a) (ha : a ≤ 1/32) :
    |L * H q q| ≤ a / 1024 := by
  have h := (H q).le_opNorm q
  have h' := h.trans (mul_le_mul_of_nonneg_right (H.le_opNorm q) (norm_nonneg q))
  rw [abs_mul, abs_of_pos hL, ← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left h' hL.le).trans
  rw [← mul_assoc, ← mul_assoc]
  have ha' := (norm_nonneg q).trans hq
  have hk := mul_le_mul hH (hq.trans ha) (norm_nonneg q) (by norm_num)
  linarith [mul_le_mul hk hq (norm_nonneg q) (by norm_num)]

private theorem slope_square {q : P} {a : ℝ} (hq : ‖q‖ ≤ a) (ha : a ≤ 1/32) :
    q.1 ^ 2 + q.2 ^ 2 ≤ a / 16 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hq
  have hx := (max_le_iff.mp hq).1
  have hy := (max_le_iff.mp hq).2
  have h := mul_le_mul hx (hx.trans ha) (abs_nonneg _) ((abs_nonneg _).trans hx)
  have k := mul_le_mul hy (hy.trans ha) (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [← sq, sq_abs] at h k
  linarith

private theorem scalar_error {a Q T U V W : ℝ}
    (hT : |T| ≤ a / 1024) (hQ : 0 ≤ Q) (hQ' : Q ≤ a / 16)
    (hU : |U| ≤ a / 1024) (hV : |V| ≤ a / 1024)
    (hW : |W| ≤ 1/1024) (ha : a ≤ 1/32) :
    |-(T + (U - V + Q * (W + U - V)) / 2)| ≤ a / 256 := by
  have h := abs_le.mp hU
  have k := abs_le.mp hV
  have w := abs_le.mp hW
  have h' : |W + U - V| ≤ 1/256 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hprod : |Q * (W + U - V)| ≤ a / 16 * (1/256) := by
    rw [abs_mul, abs_of_nonneg hQ]
    exact mul_le_mul hQ' h' (abs_nonneg _) (hQ.trans hQ')
  have ha' := abs_nonneg T
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hT, abs_le.mp hprod]

private theorem center_trace (hL : 0 < L)
    (hu : IsClassicalShrinkerGraphOn u (ball z (2 * L))) (hz : D u z = 0) :
    traceH u z + u z / 2 = 0 := by
  have h := hu.2 z (mem_ball_self (by positivity))
  have hzero : ((0, 0) : P) = 0 := rfl
  simpa [traceH, hz, hzero] using h

private theorem trace_variation (hL : 0 < L)
    (hu : IsClassicalShrinkerGraphOn u (ball z (2 * L))) (hz : D u z = 0)
    (hx : x ∈ ball z (2 * L)) (hH : L * ‖D (D u) x‖ ≤ 1/32)
    {a : ℝ} (ha : a ≤ 1/32) (hg : ‖D u x‖ ≤ a) (hv : |u x - u z| ≤ a * L)
    (hL' : L ^ 2 ≤ 1/1024) (hX : L * ‖x‖ ≤ 1/1024) (hZ : L * |u z| ≤ 1/1024) :
    |L * (traceH u x - traceH u z)| ≤ a / 256 := by
  let q := turn u x
  have hq : ‖q‖ ≤ a := (turn_le u x).trans hg
  have hT := quad_bound hL hH hq ha
  have ha' := (norm_nonneg _).trans hg
  have hU : |L * (u x - u z)| ≤ a / 1024 := by
    rw [abs_mul, abs_of_pos hL]
    linarith [mul_le_mul_of_nonneg_left hv hL.le, mul_le_mul_of_nonneg_left hL' ha']
  have hV : |L * D u x x| ≤ a / 1024 := by
    rw [abs_mul, abs_of_pos hL, ← Real.norm_eq_abs]
    have h := ((D u x).le_opNorm x).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg x))
    linarith [mul_le_mul_of_nonneg_left h hL.le, mul_le_mul_of_nonneg_left hX ha']
  have hW : |L * u z| ≤ 1/1024 := by rwa [abs_mul, abs_of_pos hL]
  have he : traceH u x + D (D u) x q q +
      (1 + (q.1 ^ 2 + q.2 ^ 2)) * (u x - D u x x) / 2 = 0 := hu.2 x hx
  have h := scalar_error hT (by positivity) (slope_square hq ha) hU hV hW ha
  convert h using 2
  linear_combination L * he - L * center_trace hL hu hz

/-- At the selected scale, the shrinker equation forces the trace error to be
small and *linear* in relative radius. In particular it is integrable after
one polar division by the radius. Only the central position is needed. -/
public theorem shrinker_trace_oscillation
    (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/256)
    (hu : IsClassicalShrinkerGraphOn u (ball z (2 * L))) (hz : D u z = 0)
    (hH : ∀ y ∈ ball z L, L * ‖D (D u) y‖ ≤ 8 * b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024) (hZ : L * |u z| ≤ 1/1024)
    (hr : r ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    |L * (traceH u (point z L r s) - traceH u z)| ≤ b * r / 32 := by
  let y := point z L r s
  have hsub : ball z L ⊆ ball z (2 * L) := ball_subset_ball (by linarith)
  have hd : ‖y - z‖ ≤ L * r := by
    simpa only [abs_of_pos hr.1] using point_dist z s hL r
  have hd' := hd.trans (mul_le_of_le_one_right hL.le hr.2.le)
  have hy : y ∈ ball z L := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (mul_lt_of_lt_one_right hL hr.2)
  have hX : L * ‖y‖ ≤ 1/1024 := by
    have h : ‖y‖ ≤ L + ‖z‖ := by
      linarith [norm_le_norm_sub_add y z]
    linarith [mul_le_mul_of_nonneg_left h hL.le]
  have hL' : L ^ 2 ≤ 1/1024 := by linarith [mul_nonneg hL.le (norm_nonneg z)]
  have hH' : L * ‖D (D u) y‖ ≤ 1/32 := by linarith [hH y hy]
  have ha : 8*b*r ≤ 1/32 := by linarith [mul_le_of_le_one_right hb.le hr.2.le]
  obtain ⟨hg, hv⟩ := grad_height hL hb hb' (hu.1.mono hsub) hz hH hr hd
  exact (trace_variation hL hu hz (hsub hy) hH' ha hg hv hL' hX hZ).trans_eq (by ring)

/-- A curvature-sized central Hessian on a shrinker forces annular defect,
unless its size is already explained by the scaled central height. -/
public theorem shrinker_energy_lower
    (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/256)
    (hu : IsClassicalShrinkerGraphOn u (ball z (2 * L))) (hz : D u z = 0)
    (hcurv : b = L * D (D u) z e₁ e₁)
    (hH : ∀ y ∈ ball z L, L * ‖D (D u) y‖ ≤ 8 * b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024) (hZ : L * |u z| ≤ b)
    (hZ' : L * |u z| ≤ 1/1024) :
    π * b ^ 2 / 128 ≤ annulusEnergy u z L := by
  have hs (r : ℝ) (hr : r ∈ Ioo (-2 : ℝ) 2) (s : ℝ) :
      ContDiffAt ℝ 2 u (point z L r s) := by
    apply hu.1.contDiffAt (isOpen_ball.mem_nhds _)
    rw [mem_ball, dist_eq_norm, mul_comm 2]
    exact (point_dist z s hL r).trans_lt (mul_lt_mul_of_pos_left (abs_lt.mpr hr) hL)
  apply annulus_energy_lower hs hz hL hb.le _
    (fun _ hr s ↦ shrinker_trace_oscillation hL hb hb' hu hz hH hsize hZ' hr s)
  have hc := center_trace hL hu hz
  unfold traceH at hc
  linarith [congrArg (L * ·) hc, mul_le_mul_of_nonneg_left (neg_le_abs (u z)) hL.le]

/-- Quantitative interior improvement at a *prescribed* physical test radius.
`η` bounds the normalized polar energy, not the area ratio. No control over
the continuity modulus of the Hessian, or derivative of the curvature, occurs. -/
public theorem shrinker_curvature_sq_le {η : ℝ}
    (hL : 0 < L) (hb : 0 ≤ b) (hb' : b ≤ 1/256)
    (hu : IsClassicalShrinkerGraphOn u (ball z (2 * L))) (hz : D u z = 0)
    (hcurv : b = L * D (D u) z e₁ e₁)
    (hH : ∀ y ∈ ball z L, L * ‖D (D u) y‖ ≤ 8 * b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024) (hZ : L * |u z| ≤ ε) (hε : ε ≤ 1/1024)
    (hη : 0 ≤ η) (henergy : annulusEnergy u z L ≤ π * η) :
    b ^ 2 ≤ ε ^ 2 + 128 * η := by
  rcases le_or_gt b ε with h | h
  · linarith [pow_le_pow_left₀ hb h 2]
  · have hbpos := lt_of_le_of_lt ((mul_nonneg hL.le (abs_nonneg _)).trans hZ) h
    have he := (shrinker_energy_lower hL hbpos hb' hu hz hcurv hH hsize
      (hZ.trans h.le) (hZ.trans hε)).trans henergy
    apply le_of_mul_le_mul_left _ pi_pos
    linarith [mul_nonneg pi_pos.le (sq_nonneg ε)]

end LeanGeometry.Ilmanen1995.PrescribedMode
