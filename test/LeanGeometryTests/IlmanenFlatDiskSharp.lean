module

import LeanGeometry.Geometry.Submanifold.CurvatureEstimate
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenFlatDiskSharp

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.FlatDisk.AtRadius

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)

/-- The witnesses can be chosen beyond any prescribed finite bound. -/
theorem unbounded_radii {ε : ℝ} (hε : 3 < ε) (L : ℝ) :
    ∃ R : ℝ, L < R ∧ 1 < R ∧ IsProperMap (disk R) ∧
      ∃ h : ContMDiff IP IE 3 (fun x ↦ (disk R x : E)),
      (∀ x, Injective (mfderiv IP IE (fun x ↦ (disk R x : E)) x)) ∧
      (∀ s ∈ Icc 1 R, materialImmersionArea (X R) h (X R ⁻¹' ball 0 s) =
        ENNReal.ofReal (Real.pi * s ^ 2)) ∧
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
  obtain ⟨R,⟨hr,_,hp,hs,hi,_,hm,_,_,_,_,_,_,_,_,hn,hf⟩,hl⟩ :=
    ((theorem3_sharp_counterexamples hε).and (eventually_gt_atTop L)).exists
  exact ⟨R,hl,hr,hp,hs,hi,hm,hn,hf⟩

/-- The endpoint three satisfies both formulas for every admissible
flat disk, while a nearby larger value fails on a concrete disk. -/
theorem endpoint_and_failure :
    (∀ R : ℝ, 1 < R → 3 * (R - 1) ^ 2 ≤ 3 * R ^ 2) ∧
    ¬ (ENNReal.ofReal (1 - (3001 / 1000 : ℝ)) *
        (∫⁻ x in X 7000 ⁻¹' ball 0 1,
          ENNReal.ofReal (materialImmersionSecondFundamentalSq (X 7000) x) ∂area 7000) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' (X 7000 ⁻¹' ball 0 1)).ncard) ≤
      (∫⁻ x in X 7000 ⁻¹' ball 0 7000,
        ENNReal.ofReal (‖materialImmersionMeanCurvature (X 7000) x‖ ^ 2) ∂area 7000) +
      ENNReal.ofReal (4 * Real.pi) *
        ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set (domain 7000))) +
      ENNReal.ofReal (24 * Real.pi * 7000 ^ 2 / ((3001 / 1000) * (7000 - 1) ^ 2)) *
        materialImmersionAnnularAreaRatio (X 7000) (area 7000) 0 7000) := by
  constructor
  · intro R hR
    linarith
  · apply (rearranged_iff (by norm_num : (1 : ℝ) < 7000)
      (by norm_num : (0 : ℝ) < 3001 / 1000)).not.mpr
    norm_num

assert_no_sorry proper
assert_no_sorry smooth
assert_no_sorry immersion
assert_no_sorry component
assert_no_sorry flat
assert_no_sorry minimal
assert_no_sorry ball_mass
assert_no_sorry annular_ratio
assert_no_sorry genus
assert_no_sorry printed_iff
assert_no_sorry rearranged_iff
assert_no_sorry above_threshold
assert_no_sorry theorem3_sharp_counterexamples
assert_no_sorry unbounded_radii
assert_no_sorry endpoint_and_failure

end LeanGeometryTests.IlmanenFlatDiskSharp
