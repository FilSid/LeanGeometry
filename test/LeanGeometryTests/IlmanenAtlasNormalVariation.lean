module

import LeanGeometry.Ilmanen1995.AtlasNormalVariation
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenAtlasNormalVariation

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
open Function Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

assert_no_sorry normal_projection_chart
assert_no_sorry annularNormalHeight_le_of_radialSq_regular
assert_no_sorry normalHeight_le_from_minimum
assert_no_sorry normalProjection_sub_le_length
assert_no_sorry exists_sliceProjection
assert_no_sorry exists_winding_of_curvature_length
assert_no_sorry exists_level_traversal_length_gt_pi_mul

example
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {C s a : ℝ} {q : E} (hW : A.HasLevelWindings q s a)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hcurv : ∀ y : A.manifold, ‖A.immersion y - q‖ = s →
      let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) ≤ C)
    (hs : 0 < s) (hsmall : a + 8 * C * (Real.pi * s) ≤ 1 / 4)
    (c : ConnectedComponents {y // atlasRadialSq A q y = s ^ 2 / 2}) :
    ∃ γ : ℝ → A.manifold, ContMDiff IR IP ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      BijOn γ (Ioc 0 (2 * Real.pi)) (levelComponent c) ∧
      Real.pi * s < ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖ :=
  A.exists_level_traversal_length_gt_pi_mul hW hC ha hcurv hs hsmall c

end LeanGeometryTests.IlmanenAtlasNormalVariation
