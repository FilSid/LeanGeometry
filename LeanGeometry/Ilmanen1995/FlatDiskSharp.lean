module

public import LeanGeometry.Ilmanen1995.FlatDisk
public import LeanGeometry.Ilmanen1995.PlanarGenus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sharp obstruction to the uniform parameter range of Theorem 3

For a radius R flat disk the exact condition in equation (10), p. 6,
is ε(R−1)² ≤ 3R². The same disk works for both the signed inequality and
the nonnegative rearrangement. For every ε above three, failure occurs
at all sufficiently large radii.
-/

namespace LeanGeometry.Ilmanen1995.FlatDisk.AtRadius

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)

public theorem genus (R : ℝ) : materialTwiceCappedGenus 2 (univ : Set (domain R)) = 0 :=
  materialTwiceCappedGenus_eq_zero_of_injective (by decide) _ continuous_subtype_val
    Subtype.val_injective

variable {R ε : ℝ}

private theorem cost_iff (hR : 1 < R) (hε : 0 < ε) :
    8 * Real.pi ≤ 24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2) ↔
      ε * (R - 1) ^ 2 ≤ 3 * R ^ 2 := by
  have h := sub_pos.mpr hR
  rw [le_div_iff₀ (by positivity),show 24 * Real.pi * R ^ 2 =
    8 * Real.pi * (3 * R ^ 2) by ring]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- The exact radius-dependent threshold in the signed real formula. -/
public theorem printed_iff (hR : 1 < R) (hε : 0 < ε) :
    ((1 - ε) * (∫ x in X R ⁻¹' ball 0 1, materialImmersionSecondFundamentalSq (X R) x ∂area R) ≤
      (∫ x in X R ⁻¹' ball 0 R, ‖materialImmersionMeanCurvature (X R) x‖ ^ 2 ∂area R) +
      4 * Real.pi * (materialTwiceCappedGenus 2 (univ : Set (domain R))).toNat -
      8 * Real.pi * (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).ncard +
      24 * Real.pi * (materialImmersionAnnularAreaRatio (X R) (area R) 0 R).toReal * R ^ 2 /
        (ε * (R - 1) ^ 2)) ↔ ε * (R - 1) ^ 2 ≤ 3 * R ^ 2 := by
  rw [← cost_iff hR hε]
  simp [flat, minimal, genus, component R (zero_lt_one.trans hR), annular_ratio R hR.le]

/-- The nonnegative rearrangement has the same exact threshold. -/
public theorem rearranged_iff (hR : 1 < R) (hε : 0 < ε) :
    (ENNReal.ofReal (1 - ε) *
        (∫⁻ x in X R ⁻¹' ball 0 1,
          ENNReal.ofReal (materialImmersionSecondFundamentalSq (X R) x) ∂area R) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).ncard) ≤
      (∫⁻ x in X R ⁻¹' ball 0 R,
        ENNReal.ofReal (‖materialImmersionMeanCurvature (X R) x‖ ^ 2) ∂area R) +
      ENNReal.ofReal (4 * Real.pi) *
        ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set (domain R))) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAnnularAreaRatio (X R) (area R) 0 R) ↔ ε * (R - 1) ^ 2 ≤ 3 * R ^ 2 := by
  have hr := zero_lt_one.trans hR
  have hd := sub_pos.mpr hR
  rw [← cost_iff hR hε]
  simp [flat, minimal, genus, component R hr, annular_ratio R hR.le]
  rw [← show ENNReal.ofReal (8 * Real.pi) = 8 * ENNReal.ofReal Real.pi by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num, ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- A concrete choice of large radii valid for every ε above three. -/
public theorem above_threshold (hε : 3 < ε) (hR : 2 * ε / (ε - 3) < R) :
    1 < R ∧ 3 * R ^ 2 < ε * (R - 1) ^ 2 := by
  have h := (div_lt_iff₀ (sub_pos.mpr hε)).mp hR
  have hr : 1 < R := by
    by_contra! hn
    linarith only [h,hε,mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hε.le)]
  exact ⟨hr,by linarith only [hε,mul_lt_mul_of_pos_right h (zero_lt_one.trans hr)]⟩


/-- For every ε above three, all sufficiently large open flat disks
are counterexamples to both forms of (10). The ball map, native measure,
area ratios and both curvature integrals refer to the same disk. -/
public theorem theorem3_sharp_counterexamples (hε : 3 < ε) :
    ∀ᶠ R : ℝ in atTop,
      1 < R ∧ 0 < ε ∧ IsProperMap (disk R) ∧ ContMDiff IP IE 3 (X R) ∧
      (∀ x, Injective (mfderiv IP IE (X R) x)) ∧
      IsMaterialImmersionArea (X R) (area R) ∧
      (∀ s ∈ Icc 1 R, area R (X R ⁻¹' ball 0 s) = ENNReal.ofReal (Real.pi * s ^ 2)) ∧
      materialImmersionAnnularAreaRatio (X R) (area R) 0 R = 1 ∧
      materialTwiceCappedGenus 2 (univ : Set (domain R)) = 0 ∧
      (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).ncard = 1 ∧
      (∀ x, materialImmersionSecondFundamentalSq (X R) x = 0 ∧
        materialImmersionMeanCurvature (X R) x = 0) ∧
      (∫ x in X R ⁻¹' ball 0 1, materialImmersionSecondFundamentalSq (X R) x ∂area R) = 0 ∧
      (∫ x in X R ⁻¹' ball 0 R, ‖materialImmersionMeanCurvature (X R) x‖ ^ 2 ∂area R) = 0 ∧
      (∫⁻ x in X R ⁻¹' ball 0 1,
        ENNReal.ofReal (materialImmersionSecondFundamentalSq (X R) x) ∂area R) = 0 ∧
      (∫⁻ x in X R ⁻¹' ball 0 R,
        ENNReal.ofReal (‖materialImmersionMeanCurvature (X R) x‖ ^ 2) ∂area R) = 0 ∧
      ¬ ((1 - ε) * (∫ x in X R ⁻¹' ball 0 1, materialImmersionSecondFundamentalSq (X R) x ∂area R) ≤
        (∫ x in X R ⁻¹' ball 0 R, ‖materialImmersionMeanCurvature (X R) x‖ ^ 2 ∂area R) +
        4 * Real.pi * (materialTwiceCappedGenus 2 (univ : Set (domain R))).toNat -
        8 * Real.pi * (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).ncard +
        24 * Real.pi * (materialImmersionAnnularAreaRatio (X R) (area R) 0 R).toReal * R ^ 2 /
          (ε * (R - 1) ^ 2)) ∧
      ¬ (ENNReal.ofReal (1 - ε) *
          (∫⁻ x in X R ⁻¹' ball 0 1,
            ENNReal.ofReal (materialImmersionSecondFundamentalSq (X R) x) ∂area R) +
        ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' (X R ⁻¹' ball 0 1)).ncard) ≤
        (∫⁻ x in X R ⁻¹' ball 0 R,
          ENNReal.ofReal (‖materialImmersionMeanCurvature (X R) x‖ ^ 2) ∂area R) +
        ENNReal.ofReal (4 * Real.pi) *
          ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set (domain R))) +
        ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
          materialImmersionAnnularAreaRatio (X R) (area R) 0 R) := by
  filter_upwards [eventually_gt_atTop (2 * ε / (ε - 3))] with R hR
  obtain ⟨hr,hfail⟩ := above_threshold hε hR
  have hp : 0 < ε := by linarith
  exact ⟨hr,hp,proper R,(smooth R).of_le (by simp),immersion R,
    materialImmersionArea_spec (X R) _,
    fun _ hs ↦ ball_mass R (zero_lt_one.trans_le hs.1) hs.2,annular_ratio R hr.le,
    genus R,component R (zero_lt_one.trans hr),fun x ↦ ⟨flat R x,minimal R x⟩,
    by simp [flat],by simp [minimal],by simp [flat],by simp [minimal],
    (printed_iff hr hp).not.mpr hfail.not_ge,(rearranged_iff hr hp).not.mpr hfail.not_ge⟩

end LeanGeometry.Ilmanen1995.FlatDisk.AtRadius
