module

import LeanGeometry.Ilmanen1995.UnitGraphRadialLevels
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUnitGraphRadialLevels

open LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology InnerProductGeometry
open scoped ContDiff Manifold RealInnerProductSpace
open ProperImmersedSurfaceSlice

assert_no_sorry HasGraphEstimateOnBall.exists_radialDomain
assert_no_sorry IsGraphRadialDomain.radial_lower
assert_no_sorry IsGraphRadialDomain.ray_lower
assert_no_sorry IsGraphRadialDomain.ray_pos
assert_no_sorry IsGraphRadialDomain.regular
assert_no_sorry IsGraphRadialDomain.surjective_of_pos
assert_no_sorry IsGraphRadialDomain.existsUnique_ray
assert_no_sorry IsGraphRadialDomain.smooth_ray
assert_no_sorry IsGraphRadialDomain.exists_smooth_circle

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/-- Apply the radial slicing results to the actual marked components at the same
scale. The choice of graph and domain precedes the choice of sphere radius. -/
theorem unitComponentRadialLevelsClient
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∀ η > 0, ∀ δ ∈ Ioc (0 : ℝ) (1 / 4), ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∃ s ∈ Icc (r/4) (r/2), ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasEmbeddedComponentSequence S p (r/4) s η V ∧ HasLocalUnitComponents W θ p s V ∧
            ∀ j, ∃ (L : Submodule ℝ E) (H : L → E) (Ω : Set L),
              IsGraphRadialDomain (surfaceVarifoldMass (V j)).support p H s δ Ω ∧
              (∀ u : L, u ≠ 0 → ∀ t : ℝ, 0 < t → t • u ∈ Ω →
                0 < t * ‖u‖ ^ 2 ∧ t * ‖u‖ ^ 2 ≤ deriv (fun z : ℝ ↦ graphRadiusSq p H (z • u)) t) ∧
              ∀ ρ ∈ Ioo (0 : ℝ) (s / 2),
                (∀ a ∈ Ω, graphRadiusSq p H a = ρ ^ 2 →
                  Surjective (fderiv ℝ (graphRadiusSq p H) a)) ∧
                (∀ u : L, u ≠ 0 → ∃! t : ℝ, 0 < t ∧ t • u ∈ Ω ∧
                  graphRadiusSq p H (t • u) = ρ ^ 2) ∧
                ∃ R : L → ℝ, BijOn (graphRayPoint p H R) (Metric.sphere 0 1)
                    ((surfaceVarifoldMass (V j)).support ∩ Metric.sphere p ρ) ∧
                  ∀ u : L, ‖u‖ = 1 → ContDiffAt ℝ ∞ (graphRayPoint p H R) u ∧
                    ∀ v : L, v ≠ 0 → ⟪u, v⟫ = 0 → fderiv ℝ (graphRayPoint p H R) u v ≠ 0 ∧
                      angle (fderiv ℝ (graphRayPoint p H R) u v) (v : E) ≤
                        Real.arccos (1 - 4 * δ ^ 2) := by
  filter_upwards [h.unit_component_graph_estimates hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, hm, he, L, H, hsmall⟩ := hq p hp
  refine ⟨m, hm, he, ?_⟩
  intro η hη δ hδ
  filter_upwards [hsmall η hη δ hδ.1, self_mem_nhdsWithin] with r hscale hr
  obtain ⟨s, hs, V, hseq, hV, _, e, hg⟩ := hscale
  refine ⟨s, hs, V, hseq, hV, ?_⟩
  intro j
  have hpos : 0 < r := hr
  have hspos : 0 < s := (div_pos hpos (by norm_num : (0 : ℝ) < 4)).trans_le hs.1
  obtain ⟨Ω, g⟩ := (hg j).exists_radialDomain hpos hspos hδ.2
  refine ⟨L (e j), H (e j), Ω, g, ?_, ?_⟩
  · intro u hu z hz ha
    exact ⟨mul_pos hz (pow_pos (norm_pos_iff.mpr hu) 2), g.ray_lower hz ha⟩
  intro ρ hρ
  refine ⟨fun _ ha heq ↦ g.surjective_of_pos ha ((pow_pos hρ.1 2).trans_eq heq.symm),
    fun _ hu ↦ g.existsUnique_ray hρ.1 hρ.2 hu, ?_⟩
  obtain ⟨R, hR, hb, ht⟩ := g.exists_smooth_circle hρ.1 hρ.2
  refine ⟨R, hb, fun u hu ↦ ⟨?_, ht u hu⟩⟩
  exact (hR u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))).2.2.2.2

assert_no_sorry unitComponentRadialLevelsClient

end LeanGeometryTests.IlmanenUnitGraphRadialLevels
