module

public import LeanGeometry.Ilmanen1995.FlatDisk
public import LeanGeometry.Ilmanen1995.PlanarGenus
import Mathlib.Tactic.Linarith

/-!
# Failure of the printed range of Theorem 3

Ilmanen (1995), p. 6, equation (10). With the outer radius fixed at two
the sharp cutoff for the flat disk is twelve. We test both the signed
real inequality and the nonnegative rearrangement used in the library.
-/

namespace LeanGeometry.Ilmanen1995.FlatDisk

open Function MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)

public theorem genus : materialTwiceCappedGenus 2 (univ : Set domain) = 0 :=
  materialTwiceCappedGenus_eq_zero_of_injective (by decide) _ continuous_subtype_val
    Subtype.val_injective

/-- The two actual curvature integrals vanish, and the printed right side
is negative exactly when `12 < ε`. -/
public theorem printed_iff {ε : ℝ} (hε : 0 < ε) :
    ((1 - ε) * (∫ x in X ⁻¹' ball 0 1, materialImmersionSecondFundamentalSq X x ∂area) ≤
      (∫ x in X ⁻¹' ball 0 2, ‖materialImmersionMeanCurvature X x‖ ^ 2 ∂area) +
      4 * Real.pi * (materialTwiceCappedGenus 2 (univ : Set domain)).toNat -
      8 * Real.pi * (ConnectedComponents.mk '' (X ⁻¹' ball 0 1)).ncard +
      24 * Real.pi * (materialImmersionAnnularAreaRatio X area 0 2).toReal * 2 ^ 2 /
        (ε * (2 - 1) ^ 2)) ↔ ε ≤ 12 := by
  simp [flat, minimal, genus, component, annular_ratio]
  norm_num
  rw [le_div_iff₀ hε]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- In the rearrangement of (10) the left side is `8π` and the right
side is `96π/ε`. Truncation of the coefficient of the zero curvature
integral has no effect. -/
public theorem fails_rearranged {ε : ℝ} (hε : 12 < ε) :
    ¬ (ENNReal.ofReal (1 - ε) *
        (∫⁻ x in X ⁻¹' ball 0 1, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' (X ⁻¹' ball 0 1)).ncard) ≤
      (∫⁻ x in X ⁻¹' ball 0 2, ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set domain)) +
      ENNReal.ofReal (24 * Real.pi * 2 ^ 2 / (ε * (2 - 1) ^ 2)) *
        materialImmersionAnnularAreaRatio X area 0 2) := by
  have hpos : 0 < ε := by linarith
  simp [flat, minimal, genus, component, annular_ratio]
  norm_num
  rw [← show ENNReal.ofReal (8 * Real.pi) = 8 * ENNReal.ofReal Real.pi by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num, ENNReal.ofReal_lt_ofReal_iff (by positivity),
    div_lt_iff₀ hpos]
  linarith [mul_lt_mul_of_pos_left hε Real.pi_pos]

/-- An unconditional smooth counterexample, including the map into the
open ball and all the geometric data on the same material domain. -/
public theorem theorem3_printed_counterexample :
    IsProperMap disk ∧ ContMDiff IP IE ∞ X ∧ (∀ x, Injective (mfderiv IP IE X x)) ∧
    IsMaterialImmersionArea X area ∧
    (∀ x, materialImmersionSecondFundamentalSq X x = 0 ∧ materialImmersionMeanCurvature X x = 0) ∧
    materialTwiceCappedGenus 2 (univ : Set domain) = 0 ∧
    (ConnectedComponents.mk '' (X ⁻¹' ball 0 1)).ncard = 1 ∧
    materialImmersionAnnularAreaRatio X area 0 2 = 1 ∧
    ¬ ((1 - (13 : ℝ)) * (∫ x in X ⁻¹' ball 0 1, materialImmersionSecondFundamentalSq X x ∂area) ≤
      (∫ x in X ⁻¹' ball 0 2, ‖materialImmersionMeanCurvature X x‖ ^ 2 ∂area) +
      4 * Real.pi * (materialTwiceCappedGenus 2 (univ : Set domain)).toNat -
      8 * Real.pi * (ConnectedComponents.mk '' (X ⁻¹' ball 0 1)).ncard +
      24 * Real.pi * (materialImmersionAnnularAreaRatio X area 0 2).toReal * 2 ^ 2 /
        (13 * (2 - 1) ^ 2)) :=
  ⟨proper, smooth, immersion, materialImmersionArea_spec X _, fun x ↦ ⟨flat x, minimal x⟩,
    genus, component, annular_ratio, (printed_iff (by norm_num : (0 : ℝ) < 13)).not.mpr (by norm_num)⟩

end LeanGeometry.Ilmanen1995.FlatDisk
