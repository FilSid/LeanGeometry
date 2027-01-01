module

import LeanGeometry.Ilmanen1995.PrescribedUnitSheets
import LeanGeometry.Ilmanen1995.UnitAnnulusApproximation
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPrescribedUnitSheets

open LeanGeometry.Ilmanen1995
open MeasureTheory Metric Set
open scoped ENNReal ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry HasLocalUnitSheets
assert_no_sorry HasLocalUnitComponents.sheets
assert_no_sorry HasLocalUnitSheets.mono
assert_no_sorry exists_macro_sheet_threshold
assert_no_sorry eventually_unit_annulus_bounds
assert_no_sorry HasMaterialSheetLimits
assert_no_sorry HasMaterialSheetLimits.mono
assert_no_sorry exists_prescribed_unit_sheet_threshold_with_limits
assert_no_sorry exists_prescribed_unit_sheet_threshold
assert_no_sorry norm_add_lt_of_closedBall_subset_ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

/-- Test the input ball and scale in (23). At least one of the selected
sheets passes through the center, even at a transverse crossing. -/
theorem sheet_through_point (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > (0 : ℝ),
    ∀ {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ},
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      ∀ p ∈ (ν (-1)).support, ∀ {s R ε : ℝ}, 0 < s → closedBall p s ⊆ ball 0 R →
        ε ∈ Ioc (0 : ℝ) ε₀ → s*R ≤ ε → Λ (closedBall p s) < ENNReal.ofReal (ε^2) →
        ∃ m : ℕ, m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E), HasLocalUnitSheets W θ p (c*s) η V ∧
            ∃ j, p ∈ (surfaceVarifoldMass (V j)).support ∧
              ∃ (φ : ℕ → ℕ) (U : ℕ → Set M), StrictMono φ ∧
                (∀ n, IsClosed (U n) ∧ IsOpen (U n ∩ (S (φ n)).position ⁻¹' ball p (c*s))) ∧
                VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (U n)) Filter.atTop (V j) := by
  obtain ⟨c, hc, ε₀, he, hs⟩ :=
    exists_prescribed_unit_sheet_threshold_with_limits D hη
  refine ⟨c, hc, ε₀, he, ?_⟩
  intro μ ν y T d W A θ τ P F ρ k t S Λ _ C B h hsel hd p hp s R ε hpos hsub hε hsize henergy
  have hsmall := (mul_le_mul_of_nonneg_left
    (norm_add_lt_of_closedBall_subset_ball hpos hsub).le hpos.le).trans (hsize.trans hε.2)
  obtain ⟨m, _, hm, V, hv, φ, U, hφ, hU, hlim⟩ := hs h hsel hd p hp hpos hsmall
    (henergy.trans_le (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)))
  obtain ⟨j, hj⟩ := (hv.2.2.2 p (mem_ball_self hv.1)).1.mp (h.2.2.2.1.symm ▸ hp)
  exact ⟨m, hm, V, hv, j, hj, φ, fun n ↦ U n j, hφ, fun n ↦ hU n j, hlim j⟩

assert_no_sorry sheet_through_point

end LeanGeometryTests.IlmanenPrescribedUnitSheets
