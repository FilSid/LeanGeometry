module

import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # Two-scale component comparisons on a common material subsequence -/

namespace LeanGeometryTests.IlmanenAtlasMaterialCuts

open Filter Function MeasureTheory Set Topology LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold Topology
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

-- Both cuts use the time and material position of the diagonal slice. No extra
-- subsequence is chosen after the finite set of test centers is given.
example (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {D : ℝ} (hd : d ≤ D) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B ∧
      ∃ L : UnconditionalShrinkerAtlasData M E S W ν θ Q,
        StrictMono L.diag ∧ Tendsto (t ∘ L.diag) atTop (𝓝 (-1)) ∧
        (∀ j, (S (L.diag j)).position =
          fun x ↦ parabolicMaterialPosition y T (k (L.diag j)) F (t (L.diag j), x)) ∧
        ∀ Z : Set E, Z.Finite → Z ⊆ (ν (-1)).support \ Q →
          ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ b ∈ Ioc (0 : ℝ) (a / 2), ∀ᶠ j in atTop,
            ∀ p ∈ Z, ∃ (m : ℕ) (r s : ℝ), 0 < m ∧ θ p = m ∧
              r ∈ Ioo a (a * 2) ∧ s ∈ Ioo b (b * 2) ∧
              let f := (S (L.diag j)).position
              HasMaterialCutTopology (f ⁻¹' Metric.closedBall p r) (f ⁻¹' Metric.sphere p r) m ∧
              HasMaterialCutTopology (f ⁻¹' Metric.closedBall p s) (f ⁻¹' Metric.sphere p s) m ∧
              ∃ i : f ⁻¹' Metric.closedBall p s ⊆ f ⁻¹' Metric.closedBall p r,
                Bijective (continuous_inclusion i).connectedComponentsMap := by
  obtain ⟨Q, hQ, L, hdiag, hnested⟩ := h.exists_atlas_with_nested_cuts hsel hd
  refine ⟨Q, hQ, L, L.strictMono_diag, hdiag.1.2.2.1,
    fun j ↦ (hdiag.1.2.2.2.1 j).2.2.1, ?_⟩
  intro Z hZ hsub
  filter_upwards [eventually_simultaneous_nested_cuts hnested hZ hsub] with a ha
  intro b hb
  filter_upwards [ha b hb] with j hj
  intro p hp
  obtain ⟨m, r, s, hm, hθ, hr, hs, hi⟩ := hj p hp
  exact ⟨m, r, s, hm, hθ, hr.1, hs.1, hr.2.2.1, hs.2.2.1, hi⟩

assert_no_sorry HasIntegralGaussianBlowup.exists_atlas_with_nested_cuts
assert_no_sorry eventually_simultaneous_nested_cuts

end LeanGeometryTests.IlmanenAtlasMaterialCuts
