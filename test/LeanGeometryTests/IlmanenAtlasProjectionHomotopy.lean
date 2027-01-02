module

import LeanGeometry.Ilmanen1995.AtlasProjectionHomotopy
import Mathlib.Util.AssertNoSorry

/-! # The relative homotopy for a displacement normal on a prescribed subset -/

namespace LeanGeometryTests.IlmanenAtlasProjectionHomotopy

open LeanGeometry.Ilmanen1995 Filter Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

example {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [CompactSpace X] (A : EmbeddedShrinkerChartAtlas E)
    {f : X → A.manifold} (hf : Continuous f) :
    ∃ ε > 0, ∀ (F : X → E) (B : Set X), Continuous F →
      (∀ x, dist (F x) (A.immersion (f x)) < ε) →
      (∀ x ∈ B, F x - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x)) →
      ∃ H : unitInterval × X → A.manifold, Continuous H ∧
        (∀ x, H (1, x) = f x) ∧ (∀ x ∈ B, ∀ t, H (t, x) = f x) ∧
        ∀ x, ∃ U ∈ 𝓝 (f x), H (0, x) ∈ U ∧
          ∀ w ∈ U, w ≠ H (0, x) →
            dist (F x) (A.immersion (H (0, x))) < dist (F x) (A.immersion w) := by
  obtain ⟨ε, hε, h⟩ := A.exists_nearest_projection_homotopy (X := X) (isCompact_range hf)
  refine ⟨ε, hε, ?_⟩
  intro F B hF hd hn
  obtain ⟨H, hc, he, hfix, _, hp⟩ := h f F hf hF (fun x ↦ mem_range_self x) hd
  refine ⟨H, hc, he, fun x hx ↦ hfix x (hn x hx), ?_⟩
  intro x
  obtain ⟨U, _, ho, hx, _, hu⟩ := hp x
  exact ⟨U, ho.mem_nhds hx, hu.self_of_nhds.2.1, hu.self_of_nhds.2.2.2⟩

-- The domain of the comparison changes with the slice, after the radius is fixed.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∀ (S : Set A.manifold) (F : S → E), S ⊆ K → Continuous F →
      (∀ x, dist (F x) (A.immersion x.val) < ε) →
      ∃ H : unitInterval × S → A.manifold, Continuous H ∧
        (∀ x, H (1, x) = x.val) ∧ ∀ x, F x - A.immersion x.val ∈
          TauCeti.normalSubspace IP A.immersion x.val → ∀ t, H (t, x) = x.val := by
  obtain ⟨ε, hε, h⟩ := A.exists_uniform_projection_homotopy hK
  refine ⟨ε, hε, ?_⟩
  intro S F hS hF hd
  obtain ⟨H, hc, he, hn, _⟩ := h Subtype.val F continuous_subtype_val hF
    (fun x ↦ hS x.property) hd
  exact ⟨H, hc, he, hn⟩

assert_no_sorry EmbeddedShrinkerChartAtlas.exists_uniform_projection_homotopy
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_nearest_projection_homotopy

end LeanGeometryTests.IlmanenAtlasProjectionHomotopy
