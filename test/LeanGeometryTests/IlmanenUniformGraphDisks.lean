module

import LeanGeometry.Ilmanen1995.UniformGraphDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUniformGraphDisks

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry HasUniformSheetEstimates.concentric_graphs
assert_no_sorry HasUniformSheetEstimates.rpow
assert_no_sorry HasConcentricGraphDisks
assert_no_sorry HasUniformSheetEstimates.disks
assert_no_sorry exists_uniform_graph_disks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    {μ ν : ℝ → Measure E} {x : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

/-- A single choice of labels gives graphic disks at both endpoints of
the interval in (23) and also gives the corrected power estimate. -/
private theorem two_disks (h : HasIntegralGaussianBlowup μ x T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ x T k t S W (ν (-1)) Λ C B) :
    ∃ σ > (0:ℝ), ∃ K > (0:ℝ), ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
      ∀ p ∈ (ν (-1)).support, ∀ r R : ℝ, 0 < R → r ∈ Ioc 0 (ε/R) →
      ball p r ⊆ ball 0 R → Λ (ball p r) < ENNReal.ofReal (ε^2) →
      ∃ (m : ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
        HasUniformSheetEstimates S W θ p r (204800*σ*r) (K * ε ^ (1/72:ℝ)) V ∧
        HasConcentricGraphDisks W p r (σ*(r/4)) (K*ε) V ∧
        HasConcentricGraphDisks W p r (σ*(r/2)) (K*ε) V := by
  obtain ⟨σ, hσ, K, hK, e, he, hu⟩ := exists_uniform_graph_disks d
  refine ⟨σ, hσ.1, K, hK, min e 1, lt_min he zero_lt_one, ?_⟩
  intro ε hε p hp r R hR hr hb hΛ
  obtain ⟨m, _, _, V, hv, hD⟩ := hu h hsel le_rfl
    ⟨hε.1, hε.2.trans (min_le_left ..)⟩ p hp hR hr hb hΛ
  have ht : r/4 ≤ r/2 := by linarith [hr.1]
  exact ⟨m, V, hv.rpow hK.le ⟨hε.1, hε.2.trans (min_le_right ..)⟩ (by norm_num),
    hD _ ⟨le_rfl, ht⟩, hD _ ⟨ht, le_rfl⟩⟩

assert_no_sorry two_disks

end LeanGeometryTests.IlmanenUniformGraphDisks
