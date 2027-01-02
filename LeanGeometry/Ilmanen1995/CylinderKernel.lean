module

public import LeanGeometry.Ilmanen1995.CylinderZoom
public import LeanGeometry.Ilmanen1995.GaussianBlowupDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The fixed-time kernel in Lemma 8(c), Ilmanen (1995), p. 15

At t = −9 the entire limiting cylinder is at squared distance at least
18 from the origin. Evaluating the kernel at −1 undercounts the correct
Gaussian integral by a factor bounded above by 9 exp(−4) < 1.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)


open LeanGeometry.Huisken1990

private theorem factor_lt : 9 * Real.exp (-4) < 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul,
    show (4:ℝ) = 2 + 2 by norm_num,Real.exp_add]
  have h : 3 < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)]
  nlinarith

private theorem kernel_compare (x : E) (hx : x ∈ cylinder (Real.sqrt (-2 * (-9)))) :
    backwardGaussian 2 0 (x-0) (-1) ≤
      9 * Real.exp (-4) * backwardGaussian 2 0 (x-0) (-9) := by
  have hx' : 18 ≤ ‖x‖^2 := by
    change x 0 ^ 2 + x 1 ^ 2 = _ at hx
    rw [Real.sq_sqrt (by norm_num)] at hx
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 2)]
  have he : Real.exp (-‖x‖^2 / 4) ≤ Real.exp (-4) * Real.exp (-‖x‖^2 / 36) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hd : ((2:ℕ) : ℝ)/2 = 1 := by norm_num
  simp only [backwardGaussian, hd, Real.rpow_neg_one, zero_sub, neg_neg, sub_zero, mul_one,
    show (4:ℝ)*9=36 by norm_num]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4*Real.pi)⁻¹)).trans_eq ?_
  field_simp

public theorem fixed_kernel_lt {m : ℝ → Measure E} {d : ℝ}
    (h : HasGaussianBlowupDensity m 0 1 limitMass d) :
    0 < d ∧ surfaceGaussianMass (limitMass (-9)) 0 0 (-1) < d := by
  have hm := h.2 (-1) (by norm_num)
  have hp : 0 < d := by
    rw [← hm.1,surfaceGaussianMass]
    refine (integral_pos_iff_support_of_nonneg
      (fun x ↦ (backwardGaussian_pos 2 (by norm_num : (-1:ℝ)<0) (x-0)).le)
      (hm.2 0 0 (by norm_num)).1).mpr ?_
    apply (Measure.mem_support_iff_forall _).mp (mem_support base)
    exact mem_of_superset univ_mem (fun x _ ↦ (backwardGaussian_pos 2
      (by norm_num : (-1:ℝ) < 0) (x-0)).ne')
  refine ⟨hp,lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left hp factor_lt)⟩
  have h9 := h.2 (-9) (by norm_num)
  rw [← h9.1,surfaceGaussianMass,surfaceGaussianMass,← integral_const_mul]
  have hi := (h9.2 0 (-8) (by norm_num)).1
  have hi' : Integrable (fun x : E ↦ backwardGaussian 2 0 (x-0) (-1)) (limitMass (-9)) := by
    norm_num [backwardGaussian] at hi ⊢
    exact hi
  refine integral_mono_ae hi' ((h9.2 0 0 (by norm_num)).1.const_mul _) ?_
  exact (ae_restrict_mem (closed_cylinder _).measurableSet).mono kernel_compare

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
