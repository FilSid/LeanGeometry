module

public import LeanGeometry.Ilmanen1995.GulliverRemovablePuncture
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A subharmonic potential for conformal maps with quadratic tension

If G is conformal and ‖ΔG‖ ≤ B ‖dG‖², the correction 4B‖G‖ to log ‖G‖²
makes the potential subharmonic for 0 < ‖G‖ and B‖G‖ ≤ 1/2.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Gradient InnerProductSpace Laplacian Set Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable def branchPotential (B s : ℝ) : ℝ :=
  Real.log s + 4 * B * Real.sqrt s

/-- Regularity away from the singular value. -/
public theorem branchPotential_smooth (B : ℝ) {s : ℝ} (h : 0 < s) :
    ContDiffAt ℝ 2 (branchPotential B) s :=
  (Real.contDiffAt_log.mpr h.ne').add (contDiffAt_const.mul (Real.contDiffAt_sqrt h.ne'))

private theorem branchPotential_deriv (B : ℝ) {s : ℝ} (h : 0 < s) :
    deriv (branchPotential B) s = s⁻¹ + 2 * B / Real.sqrt s := by
  refine Eq.trans ((Real.hasDerivAt_log h.ne').add
    ((Real.hasDerivAt_sqrt h.ne').const_mul (4 * B))).deriv ?_
  ring

private theorem branchPotential_deriv₂ (B : ℝ) {r : ℝ} (h : 0 < r) :
    deriv (deriv (branchPotential B)) (r ^ 2) = -1 / r ^ 4 - B / r ^ 3 := by
  have hpos := sq_pos_of_pos h
  have he : deriv (branchPotential B) =ᶠ[𝓝 (r ^ 2)]
      (fun s ↦ s⁻¹ + 2 * B / Real.sqrt s) :=
    (eventually_gt_nhds hpos).mono fun _ hs ↦ branchPotential_deriv B hs
  have hd := ((hasDerivAt_id (r ^ 2)).inv hpos.ne').add
    ((hasDerivAt_const (r ^ 2) (2 * B)).div (Real.hasDerivAt_sqrt hpos.ne') (Real.sqrt_pos.2 hpos).ne')
  refine he.deriv_eq.trans (hd.deriv.trans ?_)
  rw [Real.sqrt_sq h.le]
  simp only [id_eq]
  field_simp
  ring

private theorem corrected_chain_nonneg {g d r a B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : B * r ≤ 1 / 2)
    (hg : g ≤ 4 * r ^ 2 * a) (hd : (4 - 2 * r * B) * a ≤ d) :
    0 ≤ (-1 / r ^ 4 - B / r ^ 3) * g + ((r ^ 2)⁻¹ + 2 * B / r) * d := by
  have hl : -1 / r ^ 4 - B / r ^ 3 ≤ 0 :=
    sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans
      (div_nonneg hB (by positivity)))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonpos_left hg hl)
    (mul_le_mul_of_nonneg_left hd (by positivity)))
  calc
    0 ≤ (2 - 4 * (B * r)) * B * a / r :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hB) ha) hr.le
    _ = _ := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℂ → E} {z : ℂ}

private theorem sq_norm_gradient_bound (hG : DifferentiableAt ℝ G z) :
    ‖∇ (fun w ↦ ‖G w‖ ^ 2) z‖ ^ 2 ≤ 4 * ‖G z‖ ^ 2 * ‖fderiv ℝ G z‖ ^ 2 := by
  have h : ‖∇ (fun w ↦ ‖G w‖ ^ 2) z‖ ≤ 2 * (‖G z‖ * ‖fderiv ℝ G z‖) := by
    rw [gradient, LinearIsometryEquiv.norm_map, hG.hasFDerivAt.norm_sq.fderiv,
      two_smul]
    have h := (innerSL ℝ (G z)).opNorm_comp_le (fderiv ℝ G z)
    rw [innerSL_apply_norm] at h
    exact (norm_add_le _ _).trans (by linarith only [h])
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h).trans_eq (by ring)

/-- Pointwise subharmonicity, using neither an order hypothesis nor a prior
area expansion. -/
public theorem laplacian_branchPotential_nonneg {B : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (h0 : 0 < ‖G z‖)
    (hn : ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖)
    (ho : ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0)
    (hB : 0 ≤ B) (hb : B * ‖G z‖ ≤ 1 / 2)
    (hΔ : ‖Δ G z‖ ≤ B * ‖fderiv ℝ G z‖ ^ 2) :
    0 ≤ Δ (fun w ↦ branchPotential B (‖G w‖ ^ 2)) z := by
  let s (w : ℂ) := ‖G w‖ ^ 2
  have hs : ContDiffAt ℝ 2 s z := hG.norm_sq ℝ
  have hp : 0 < s z := sq_pos_of_pos h0
  have hd : (4 - 2 * ‖G z‖ * B) * ‖fderiv ℝ G z‖ ^ 2 ≤ Δ s z := by
    have hinner := (abs_real_inner_le_norm (G z) (Δ G z)).trans
      (mul_le_mul_of_nonneg_left hΔ (norm_nonneg _))
    have he : ‖fderiv ℝ G z‖ = ‖fderiv ℝ G z 1‖ := norm_clm_eq_norm_one_of_conformal hn ho
    unfold s
    rw [hG.laplacian_norm_sq Complex.orthonormalBasisOneI, Fin.sum_univ_two]
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← hn, ← he]
    linarith only [(abs_le.mp hinner).1]
  change 0 ≤ Δ (branchPotential B ∘ s) z
  rw [(branchPotential_smooth B hp).laplacian_comp hs, branchPotential_deriv B hp]
  change 0 ≤ deriv (deriv (branchPotential B)) (‖G z‖ ^ 2) * ‖∇ s z‖ ^ 2 +
    ((‖G z‖ ^ 2)⁻¹ + 2 * B / Real.sqrt (‖G z‖ ^ 2)) * Δ s z
  rw [branchPotential_deriv₂ B h0, Real.sqrt_sq h0.le]
  exact corrected_chain_nonneg h0 hB (sq_nonneg _) hb
    (sq_norm_gradient_bound (hG.differentiableAt two_ne_zero)) hd

end LeanGeometry.Ilmanen1995
