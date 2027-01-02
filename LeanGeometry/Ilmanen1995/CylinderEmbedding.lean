module

public import LeanGeometry.Ilmanen1995.CylinderFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proper embedded slices of the shrinking cylinder -/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)

variable {R : ℝ}

private def recover (R : ℝ) (y : E) : P :=
  (Real.exp (y 2) * (y 0 / R), Real.exp (y 2) * (y 1 / R))

private theorem recover_smooth (R : ℝ) : ContDiff ℝ ∞ (recover R) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun y : E ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((h 2).exp.mul ((h 0).div_const _)).prodMk ((h 2).exp.mul ((h 1).div_const _))

private theorem recover_slice (hR : 0 < R) : recover R ∘ slice R = (Subtype.val : M → P) := by
  funext x
  have hx := length_pos x
  change (Real.exp (Real.log (length x.val)) * (R * (x.val.1 / length x.val) / R),
    Real.exp (Real.log (length x.val)) * (R * (x.val.2 / length x.val) / R)) = x.val
  rw [Real.exp_log hx]
  ext <;> field_simp

public theorem range_slice (hR : 0 < R) : Set.range (slice R) = cylinder R := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hx := length_pos x
    change (R * (x.val.1 / length x.val))^2 + (R * (x.val.2 / length x.val))^2 = R^2
    field_simp
    rw [length_sq]
  intro hy
  change y 0 ^ 2 + y 1 ^ 2 = R ^ 2 at hy
  let x := recover R y
  have he := Real.exp_pos (y 2)
  have hx : length x = Real.exp (y 2) := by
    apply (sq_eq_sq₀ (show 0 ≤ length x from Real.sqrt_nonneg _) he.le).mp
    rw [length_sq]
    change (Real.exp (y 2) * (y 0 / R))^2 + (Real.exp (y 2) * (y 1 / R))^2 = _
    rw [mul_pow, mul_pow, ← mul_add, div_pow, div_pow, ← add_div, hy,
      div_self (by positivity : R^2 ≠ 0), mul_one]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx
    simp [length] at hx
    exact he.ne hx
  refine ⟨⟨x, hx0⟩, ?_⟩
  ext i
  fin_cases i
  · change R * (x.1 / length x) = y 0
    rw [hx]
    change R * (Real.exp (y 2) * (y 0 / R) / Real.exp (y 2)) = _
    field_simp
  · change R * (x.2 / length x) = y 1
    rw [hx]
    change R * (Real.exp (y 2) * (y 1 / R) / Real.exp (y 2)) = _
    field_simp
  · change Real.log (length x) = y 2
    rw [hx, Real.log_exp]

public theorem closed_cylinder (R : ℝ) : IsClosed (cylinder R) :=
  isClosed_eq (by fun_prop : Continuous (fun y : E ↦ y 0 ^ 2 + y 1 ^ 2)) continuous_const

public theorem closedEmbedding (hR : 0 < R) : IsClosedEmbedding (slice R) := by
  refine ⟨IsEmbedding.of_comp (slice_smooth R).continuous (recover_smooth R).continuous ?_, ?_⟩
  · rw [recover_slice hR]
    exact IsEmbedding.subtypeVal
  rw [range_slice hR]
  exact closed_cylinder R

public theorem injective (hR : 0 < R) : Injective (slice R) := (closedEmbedding hR).injective
public theorem proper (hR : 0 < R) : IsProperMap (slice R) := (closedEmbedding hR).isProperMap

public theorem immersion (hR : 0 < R) (x : M) : Injective (mfderiv IP IE (slice R) x) := by
  have hchart : (chartAt P x).MDifferentiable IP IP :=
    ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)⟩
  have h : Injective (mfderiv IP IP (recover R ∘ slice R) x) := by
    rw [recover_slice hR]
    exact hchart.mfderiv_injective (mem_chart_source P x)
  rw [mfderiv_comp x ((contMDiff_iff_contDiff.mpr (recover_smooth R)) _ |>.mdifferentiableAt
    (by simp)) ((slice_smooth R x).mdifferentiableAt (by simp))] at h
  exact fun _ _ he ↦ h (congrArg (mfderiv IE IP (recover R) (slice R x)) he)

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
