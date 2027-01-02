module

import LeanGeometry.Ilmanen1995.ConnectedAtlasCover
import LeanGeometry.Ilmanen1995.GlobalChartSeamBudget
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenConnectedAtlasCover

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Metric Set
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold}

assert_no_sorry exists_connected_chart_cover

example (hK : IsCompact K) :
    ∃ (m : ℕ) (e : Fin m → OpenPartialHomeomorph A.manifold E2) (Z : Fin m → Set E2)
      (H ρ : ℝ), (∀ i, ContMDiffOn IP I2 ∞ (e i) (e i).source) ∧
      (∀ i, ContMDiffOn I2 IP ∞ (e i).symm (e i).target) ∧
      (∀ i, IsCompact (Z i)) ∧ (∀ i, Z i ⊆ (e i).target) ∧ 1 ≤ H ∧ 0 < ρ ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < ρ → ∀ W : Set A.manifold, IsPreconnected W → x ∈ W →
        W ⊆ A.immersion ⁻¹' ball (A.immersion x) r →
        ∃ i, x ∈ (e i).source ∧ closedBall (e i x) (H * r) ⊆ Z i ∧
          W ⊆ (e i).symm '' closedBall (e i x) (H * r) :=
  A.exists_connected_chart_cover hK

/-- The seam budget's padding works around every point of the patch in chart coordinates. -/
theorem connected_patch_padding_client (hK : IsCompact K) :
    ∃ (m : ℕ) (e : Fin m → OpenPartialHomeomorph A.manifold E2) (H ρ R : ℝ),
      1 ≤ H ∧ 0 < ρ ∧ 0 < R ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < ρ → ∀ W : Set A.manifold, IsPreconnected W → x ∈ W →
        W ⊆ A.immersion ⁻¹' ball (A.immersion x) r →
        ∃ i, W ⊆ (e i).source ∧ ∀ y ∈ W, dist (e i y) (e i x) ≤ H * r ∧
          closedBall (e i y) (2 * R) ⊆ (e i).target := by
  obtain ⟨m, e, Z, H, ρ, he, he', hZ, ht, hH, hρ, hpatch⟩ := A.exists_connected_chart_cover hK
  obtain ⟨R, hR, hpad, _⟩ := exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover
    e he he' Z hZ ht
  refine ⟨m, e, H, ρ, R, hH, hρ, hR, ?_⟩
  intro x hx r hr hrρ W hW hxW hsub
  obtain ⟨i, _, hdisk, hw⟩ := hpatch x hx r hr hrρ W hW hxW hsub
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hw hy
    exact (e i).map_target (ht i (hdisk hz))
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hw hy
    rw [(e i).right_inv (ht i (hdisk hz))]
    exact ⟨mem_closedBall.mp hz, (closedBall_subset_cthickening (hdisk hz) _).trans (hpad i)⟩

assert_no_sorry connected_patch_padding_client

end LeanGeometryTests.IlmanenConnectedAtlasCover
