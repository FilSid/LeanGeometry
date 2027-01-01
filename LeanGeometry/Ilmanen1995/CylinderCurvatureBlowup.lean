module

public import LeanGeometry.Ilmanen1995.CylinderMCF
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Curvature diverges along every choice of points on the cylinder -/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

public theorem meanCurvature_norm {t : ℝ} (ht : t < 1) (x : M) :
    ‖materialImmersionMeanCurvature (slice (radius t)) x‖ = (radius t)⁻¹ := by
  let u : E := !₂[x.val.1 / length x.val, x.val.2 / length x.val, 0]
  have hx := length_pos x
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, Fin.sum_univ_succ, Real.norm_eq_abs, div_pow, ← add_div, ← length_sq,
      div_self (by positivity : length x.val ^ 2 ≠ 0)]
  have he : (fun s ↦ flow (s,x)) =
      fun s ↦ radius s • u + !₂[0,0,Real.log (length x.val)] := by
    funext s
    ext i
    fin_cases i <;> simp [flow, slice, param, u]
  have h := velocity ht x
  rw [he] at h
  rw [h.unique (((radius_deriv ht).smul_const u).add_const _), norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (radius_pos ht)), hu, mul_one]

public theorem curvature_blowup (x : ℝ → M) :
    Tendsto (fun t ↦ ‖materialImmersionMeanCurvature (slice (radius t)) (x t)‖)
      (𝓝[<] (1:ℝ)) atTop := by
  have hr : Tendsto radius (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous radius := by unfold radius; fun_prop
      simpa [radius] using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht using radius_pos ht
  refine (tendsto_inv_nhdsGT_zero.comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (meanCurvature_norm ht (x t)).symm

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
