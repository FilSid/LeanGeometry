module

import LeanGeometry.Ilmanen1995.CompactChartSpeed
import LeanGeometry.Ilmanen1995.AtlasGenusSeamExcision
import LeanGeometry.Ilmanen1995.AtlasCompactSubsurface
import Mathlib.Util.AssertNoSorry

/-! # Uniform speed on the merged chart balls of the shrinker atlas -/

namespace LeanGeometryTests.IlmanenCompactChartSpeed

open Function MeasureTheory Set Metric LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

-- Use the very same padded chart radius obtained in the ball-merging theorem.
example {m : ℕ} (e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2)
    (he : ∀ j, ContMDiffOn IP 𝓘(ℝ,E2) ∞ (e j) (e j).source)
    (he' : ∀ j, ContMDiffOn 𝓘(ℝ,E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2) (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).target) :
    ∃ R > 0, (∀ j, cthickening (2 * R) (K j) ⊆ (e j).target) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : Fin m) (c : E2) (r : ℝ), 0 < r → r < R →
        (closedBall c r ∩ K j).Nonempty →
        closedBall c R ⊆ (e j).target ∧
        (∀ z ∈ closedBall c R, ∀ w ∈ closedBall c R,
          dist (D.atlas.immersion ((e j).symm z)) (D.atlas.immersion ((e j).symm w)) ≤
            C * dist z w) ∧
        ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall c R →
          ContMDiffAt 𝓘(ℝ) IP ∞ ((e j).symm ∘ γ) t ∧
          ‖deriv (D.atlas.immersion ∘ (e j).symm ∘ γ) t‖ ≤ C * ‖deriv γ t‖ := by
  obtain ⟨R,_,hR,_,hpad,_⟩ :=
    exists_pairwise_disjoint_locally_tiny_multiChart_closedBalls_cover e he he' K
      (fun j ↦ (hK j).1) (fun j ↦ (hK j).2)
  exact ⟨R,hR,hpad,exists_compact_chart_speed e he' K (fun j ↦ (hK j).1) hpad
    D.atlas.immersion D.atlas.contMDiff_immersion⟩

assert_no_sorry exists_compact_chart_speed

end LeanGeometryTests.IlmanenCompactChartSpeed
