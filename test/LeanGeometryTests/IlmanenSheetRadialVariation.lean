module

import LeanGeometry.Ilmanen1995.SheetRadialVariation
import LeanGeometry.Ilmanen1995.LocalUnitSheets
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSheetRadialVariation

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
    {p₀ p : E} {s R β : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

example {θ : E → ℝ} {η : ℝ} (hη : η ≤ 1)
    (hc : HasLocalUnitSheets W θ p₀ s η V) (h : HasMaterialSheetLimits S p₀ s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    (j : Fin m) (hR : R ∈ Ioc (0:ℝ) s) (hsub : closedBall p R ⊆ ball p₀ s)
    (hsmall : Λ (closedBall p₀ s) < ENNReal.ofReal β)
    (hs : ∀ᵐ q ∂V j, q.1 ∈ ball p R → ‖(q.1-p)-q.2.val (q.1-p)‖ ≤ (1/4)*‖q.1-p‖) :
    (∫ q in Prod.fst ⁻¹' ball p (R/2), ‖(q.1-p)-q.2.val (q.1-p)‖^2 ∂(V j)) ≤
      4624 * R^4 * β := by
  let := hc.2.1.1 j
  refine h.integral_radialExcess_le hsel j hR.1 (ball_subset_closedBall.trans hsub)
    ((measure_mono (hsub.trans ball_subset_closedBall)).trans_lt hsmall) ?_ hs
  intro r hr
  have hp := hsub (mem_closedBall_self hR.1.le)
  exact ((hc.2.2.1 j).1 p hp r ⟨hr.1, hr.2.trans hR.2⟩).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
      (sq_nonneg _))

assert_no_sorry HasMaterialSheetLimits.integral_le_of_curvature_budget
assert_no_sorry HasMaterialSheetLimits.weighted_normal_variation_le
assert_no_sorry HasMaterialSheetLimits.integral_radialExcess_le

end LeanGeometryTests.IlmanenSheetRadialVariation
