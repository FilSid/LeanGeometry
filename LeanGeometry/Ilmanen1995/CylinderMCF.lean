module

public import LeanGeometry.Ilmanen1995.CylinderArclength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The arclength chart computes the material velocity at every point -/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff Topology InnerProductSpace

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → P)

variable {R t : ℝ}

private def polar (R : ℝ) (x : P) : P :=
  (Real.exp x.2 * Real.cos (x.1 / R), Real.exp x.2 * Real.sin (x.1 / R))

private theorem polar_length (R : ℝ) (x : P) : length (polar R x) = Real.exp x.2 := by
  apply (sq_eq_sq₀ (show 0 ≤ length (polar R x) from Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
  rw [length_sq]
  unfold polar
  dsimp only
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private theorem polar_cover (hR : 0 < R) (x : M) : ∃ z : P, polar R z = x.val := by
  let w : ℂ := ⟨x.val.1, x.val.2⟩
  have hn : ‖w‖ = length x.val := by
    rw [Complex.norm_def, Complex.normSq_apply, length, sq, sq]
  have hw : w ≠ 0 := norm_pos_iff.mp (hn.symm ▸ length_pos x)
  refine ⟨(R * w.arg, Real.log ‖w‖), ?_⟩
  unfold polar
  dsimp only
  rw [Real.exp_log (norm_pos_iff.mpr hw), mul_div_cancel_left₀ _ hR.ne',
    Complex.cos_arg hw, Complex.sin_arg w, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw),
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

private theorem polar_param (R S : ℝ) (z : P) :
    param S (polar R z) = S • radial (z.1 / R) + !₂[0,0,z.2] := by
  rw [param, polar_length, Real.log_exp]
  unfold polar radial
  ext i
  fin_cases i <;> simp [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

private theorem chart_arc (x : M) (R : ℝ) :
    (slice R ∘ (chartAt P x).symm) ∘ polar R = arc R := by
  funext z
  have hn : polar R z ≠ 0 := by
    intro h
    have hp := polar_length R z
    rw [h] at hp
    simp [length] at hp
    exact (Real.exp_pos _).ne hp
  let y : M := ⟨polar R z, hn⟩
  have hy : y ∈ (chartAt P x).source := mem_chart_source P y
  change slice R ((chartAt P x).symm ((chartAt P x) y)) = _
  rw [(chartAt P x).left_inv hy]
  change param R (polar R z) = _
  rw [polar_param]
  ext i
  fin_cases i <;> simp [radial, arc]

public theorem radius_deriv (ht : t < 1) : HasDerivAt radius (-(radius t)⁻¹) t := by
  have hs : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u)) (-2) t := by
    simpa using (((hasDerivAt_id' t).const_sub 1).const_mul 2)
  have h := hs.sqrt (show 2 * (1 - t) ≠ 0 by linarith)
  rw [show (-2:ℝ) / (2 * Real.sqrt (2 * (1-t))) = -(radius t)⁻¹ by
    unfold radius; rw [neg_div, mul_comm 2, div_mul_cancel_right₀]; norm_num] at h
  exact h

public theorem velocity (ht : t < 1) (x : M) :
    HasDerivAt (fun u ↦ flow (u,x)) (materialImmersionMeanCurvature (slice (radius t)) x) t := by
  let R := radius t
  have hR : 0 < R := radius_pos ht
  obtain ⟨z, hz⟩ := polar_cover hR x
  let G := slice R ∘ (chartAt P x).symm
  have hx : polar R z ∈ (chartAt P x).target := by
    rw [hz]
    exact (chartAt P x).map_source (mem_chart_source P x)
  have hs := (slice_smooth R).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
  have hG : ContDiffAt ℝ 2 G (polar R z) :=
    ((contDiffOn_comp_nativeChartInverse _ hs x).contDiffAt
      ((chartAt P x).open_target.mem_nhds hx)).of_le (by decide)
  have hi : Injective (fderiv ℝ G (polar R z)) :=
    injective_fderiv_comp_nativeChartInverse _ hs (immersion hR) x hx
  have hφ : ContDiffAt ℝ 2 (polar R) z := by unfold polar; fun_prop
  have hcomp : G ∘ polar R = arc R := chart_arc x R
  have hinj : Injective (fderiv ℝ (polar R) z) := by
    have hi' := arc_immersion hR z
    rw [← hcomp, fderiv_comp z (hG.differentiableAt (by decide))
      (hφ.differentiableAt (by decide))] at hi'
    exact fun _ _ he ↦ hi' (congrArg (fderiv ℝ G (polar R z)) he)
  have hbij : Bijective (fderiv ℝ (polar R) z) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (polar R) z).toLinearMap)).mp hinj⟩
  have he : ⇑(Module.Basis.finTwoProd ℝ) = frame := by funext i; fin_cases i <;> simp
  have hcurv := chartMeanCurvatureVector_comp_basis hφ hG hbij hi
    (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
  rw [hcomp, he, arc_curvature hR, hz] at hcurv
  have hf : (fun u ↦ flow (u,x)) =
      fun u ↦ radius u • radial (z.1 / R) + !₂[0,0,z.2] := by
    funext u
    change param (radius u) x.val = _
    rw [← hz, polar_param]
  rw [hf]
  change HasDerivAt _ (chartMeanCurvatureVector G frame x.val) t
  rw [← hcurv]
  exact ((radius_deriv ht).smul_const _).add_const _

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
