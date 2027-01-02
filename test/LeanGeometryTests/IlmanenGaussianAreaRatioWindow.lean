module

import LeanGeometry.Ilmanen1995.GaussianAreaRatioWindow
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenGaussianAreaRatioWindow

open LeanGeometry.Ilmanen1995
open MeasureTheory Metric Set
assert_no_sorry HasIntegralGaussianBlowup.closedBall_mass_le
assert_no_sorry exists_gaussian_area_ratio_window

/-- A fixed fraction of the prescribed scale carries a definite amount of
mass, with the same quantitative density ceiling throughout the family. -/
private theorem positiveMassWindowClient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : ℝ} :
    ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {μ ν : ℝ → Measure E} {y : E} {T d : ℝ}
        {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
        {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E},
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d → d ≤ D →
      ∀ p ∈ (ν (-1)).support, ∀ {s : ℝ}, 0 < s → s * (‖p‖ + s) ≤ ε₀ →
      ∃ a : ℝ, c * s ≤ a ∧ 2 * a ≤ s ∧
        Real.pi * (1/4) * a ^ 2 < (ν (-1)).real (ball p a) ∧
        (ν (-1)).real (closedBall p a) ≤ gaussianBallGrowthConstant * d * a ^ 2 := by
  obtain ⟨c, hc, ε₀, he, hw⟩ := exists_gaussian_area_ratio_window
    (D := D) (σ := 1/4) (κ := 1/2) (by norm_num) (by norm_num)
  refine ⟨c, hc, ε₀, he, ?_⟩
  intro μ ν y T d W A θ τ P h hd p hp s hs hsm
  obtain ⟨a, ha, ha', b, hb, _, hr⟩ := hw h hd p hp hs hsm
  have hap := (mul_pos hc hs).trans_le ha
  refine ⟨a, ha, ha', ?_, h.closedBall_mass_le p hap⟩
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1/4 ≤ b - 1/4)
      Real.pi_pos.le) (sq_nonneg _)) (hr a ⟨by linarith, by linarith⟩).1

assert_no_sorry positiveMassWindowClient
end LeanGeometryTests.IlmanenGaussianAreaRatioWindow
