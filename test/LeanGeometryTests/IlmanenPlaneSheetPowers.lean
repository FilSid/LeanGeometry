module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents
import LeanGeometry.Ilmanen1995.PlaneSheetGraphEstimate
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.UniformPlaneSheetEstimates

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    {μ ν : ℝ → Measure E} {x : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

/-- All active labels and intermediate radii share one estimate in any
ambient dimension, including the exponent stated after (23) for n ≥ 4. -/
private theorem concentric_disks (h : HasIntegralGaussianBlowup μ x T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ x T k t S W (ν (-1)) Λ C B) :
    ∃ σ > (0:ℝ), ∃ K > (0:ℝ), ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
      ∀ p ∈ (ν (-1)).support, ∀ r R : ℝ, 0 < R → r ∈ Ioc 0 (ε/R) →
      ball p r ⊆ ball 0 R → Λ (ball p r) < ENNReal.ofReal (ε^2) →
      ∃ (m : ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
        HasUniformSheetEstimates S W θ p r (204800*σ*r) (K*ε) V ∧
        ∀ s ∈ Icc (r/4) (r/2), let n : ℝ := Module.finrank ℝ E
          HasConcentricGraphDisks W p r (σ*s) (K*ε) V ∧
          HasConcentricGraphDisks W p r (σ*s) (K * ε ^ (1/(8*n*(2*n-3)))) V ∧
          (4 ≤ n → HasConcentricGraphDisks W p r (σ*s) (K * ε ^ (1/(8*n*(n-3)))) V) := by
  obtain ⟨σ, hσ, K, hK, e, he, hu⟩ := exists_uniform_graph_disks d
  refine ⟨σ, hσ.1, K, hK, min e 1, lt_min he zero_lt_one, ?_⟩
  intro ε hε p hp r R hR hr hb hΛ
  obtain ⟨m, _, _, V, hv, hD⟩ := hu h hsel le_rfl
    ⟨hε.1, hε.2.trans (min_le_left ..)⟩ p hp hR hr hb hΛ
  exact ⟨m, V, hv, fun s hs ↦ ⟨hD s hs,
    (hD s hs).dimension_powers hK.le ⟨hε.1, hε.2.trans (min_le_right ..)⟩ (P 0 p)⟩⟩

assert_no_sorry exists_normal_height_of_plane_patch
assert_no_sorry HasLocalUnitSheets.plane_graph_estimate_of_curvatures
assert_no_sorry HasLocalUnitSheets.improved_plane_graph_estimate
assert_no_sorry exists_uniform_sheet_estimates
assert_no_sorry exists_uniform_graph_disks
assert_no_sorry HasConcentricGraphDisks.dimension_powers
assert_no_sorry concentric_disks

end LeanGeometryTests.UniformPlaneSheetEstimates
