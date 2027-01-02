module

import LeanGeometry.Ilmanen1995.MaterialNormalVariation
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMaterialNormalVariation

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Function MeasureTheory Metric Set
open scoped ContDiff Manifold
assert_no_sorry norm_chartGradient_chartNormalWeight_le
assert_no_sorry chart_normal_variation_le
assert_no_sorry integral_le_zero_of_material_variation
assert_no_sorry setIntegral_le_zero_of_material_variation
assert_no_sorry weighted_normal_variation_le

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)
variable {M E : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

/-- Vanishing curvature energy controls every marked test on every
whole piece, even if other sheets enter the ball. -/
private theorem zeroEnergyPiece (S : ProperImmersedSurfaceSlice M E)
    (hC : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    {p : E} {R : ℝ} {A : Set M} (ha : IsClosed A)
    (ho : IsOpen (A ∩ S.position ⁻¹' ball p R)) (hR : 0 < R)
    (hz : S.curvatureEnergyMeasure (closedBall p R) = 0)
    (Y : E → E) (w : E → ℝ) (hY : ContDiff ℝ 1 Y) (hw : Continuous w)
    (hkY : HasCompactSupport Y) (hkw : HasCompactSupport w)
    (hsY : tsupport Y ⊆ ball p R) (hsw : tsupport w ⊆ ball p R)
    (hw₀ : ∀ x, 0 ≤ w x) (hYw : ∀ x, ‖Y x‖ ≤ w x * ‖x-p‖)
    (hwR : ∀ x, w x * ‖x-p‖^4 ≤ R) :
    (∫ q, ‖(q.1-p)-q.2.val (q.1-p)‖^2 * (surfaceVarifoldDivergence Y q - w q.1 / 4)
      ∂(S.partVarifold A)) ≤ 0 := by
  simpa only [Measure.real, hz, ENNReal.toReal_zero, mul_zero] using
    S.weighted_normal_variation_le hC ha ho hR Subset.rfl Y w hY hw hkY hkw hsY hsw hw₀ hYw hwR

assert_no_sorry zeroEnergyPiece
end LeanGeometryTests.IlmanenMaterialNormalVariation
