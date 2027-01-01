module

import LeanGeometry.Ilmanen1995.CompactAtlasProjection
import Mathlib.Util.AssertNoSorry

/-! # All moving points over a compact window use the same projection radius -/

namespace LeanGeometryTests.IlmanenCompactAtlasProjection

open LeanGeometry.Ilmanen1995 Filter Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∃ (s : Finset A.manifold) (V : A.manifold → Set A.manifold)
      (p : A.manifold → E → A.manifold), K ⊆ ⋃ i ∈ s, V i ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ V i ∩ V j, ∀ z ∈ ball (A.immersion x) ε,
        p i z = p j z ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ (p i) z ∧
        dist z (A.immersion (p i z)) ≤ dist z (A.immersion x) ∧
        (p i z = x ↔ z - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x) := by
  obtain ⟨ε, hε, P, s, V, U, p, hcov, h⟩ := A.exists_uniform_nearest_projection hK
  refine ⟨ε, hε, s, V, p, hcov, ?_⟩
  intro i hi j hj x hx z hz
  obtain ⟨_, hsub, _, hp⟩ := h i hi
  obtain ⟨he, hs, _, hn, hmin, hfix⟩ := hp x hx.1 z hz
  refine ⟨he.symm.trans ((h j hj).2.2.2 x hx.2 z hz).1, hs, ?_, ?_⟩
  · rw [← he]
    by_cases hxp : x = P x z
    · rw [← hxp]
    exact (hmin _ (hsub hx.1) hxp).le
  · rw [← he]
    exact ⟨fun hpx ↦ hpx ▸ hn, hfix⟩

assert_no_sorry EmbeddedShrinkerChartAtlas.exists_uniform_nearest_projection

end LeanGeometryTests.IlmanenCompactAtlasProjection
