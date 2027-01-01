module

import LeanGeometry.Ilmanen1995.MaterialProjection
import Mathlib.Util.AssertNoSorry

/-! # A compact-window tolerance controls the relative homotopy of a later cut -/

namespace LeanGeometryTests.IlmanenMaterialProjection

open LeanGeometry.Ilmanen1995 Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace Plane M]

example (A : EmbeddedShrinkerChartAtlas E) {K Q : Set E}
    (hK : IsCompact K) (hQ : IsClosed Q) (hKQ : K ⊆ Qᶜ)
    (hproper : ∀ L : Set E, IsCompact L → L ⊆ Qᶜ → IsCompact (A.immersion ⁻¹' L)) :
    ∃ ε > 0, ∀ (X : M → E), Continuous X →
      ∀ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        (∀ y : V, dist (X (g y).val) (A.immersion y.val) < ε) →
        ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ) (D : ι → Opens A.manifold),
          Pairwise (Disjoint on fun i ↦ (D i : Set A.manifold)) →
          (∀ i, D i ≤ V ∧ Nonempty (Diffeomorph IP IP (D i) CollaredRegion.modelDisk ∞)) →
          (∀ i, ∀ y : V, y.val ∈ D i → i ∈ t ∧ X (g y).val ∈ ball (c i) (s i)) →
          (∀ y : V, (∀ i, y.val ∉ D i) → X (g y).val - A.immersion y.val ∈
            TauCeti.normalSubspace IP A.immersion y.val) →
          ∀ B ⊆ X ⁻¹' K, ∀ hB : B ⊆ U,
            (∀ x ∈ frontier B, ∀ i ∈ t, X x ∉ closedBall (c i) (s i)) →
            let f := fun x : B ↦ (g.symm ⟨x.val, hB x.property⟩).val
            ∃ H : unitInterval × B → A.manifold, Continuous H ∧
              (∀ x, H (1, x) = f x) ∧ (∀ x : B, x.val ∈ frontier B → H (0, x) = f x) ∧
              ∀ x, ∃ W ∈ 𝓝 (f x), H (0, x) ∈ W ∧
                IsMinOn (fun w ↦ dist (X x.val) (A.immersion w)) W (H (0, x)) := by
  obtain ⟨ε, hε, h⟩ := A.exists_material_projection_tolerance (M := M) hK hQ hKQ hproper
  refine ⟨ε, hε, ?_⟩
  intro X hX V U g hd ι t c s D hdisj hD hball hn B hBK hB hb f
  obtain ⟨H, hc, he, hfix, _, hp⟩ :=
    (h X hX V U g hd t c s D hdisj hD hball hn B hBK hB).exists_relative_homotopy _ hb
  refine ⟨H, hc, he, fun x hx ↦ hfix x hx 0, ?_⟩
  intro x
  obtain ⟨W, _, ho, hx, _, hw⟩ := hp x
  refine ⟨W, ho.mem_nhds hx, hw.self_of_nhds.2.1, ?_⟩
  intro w hmem
  by_cases hwe : w = H (0, x)
  · subst w
    exact le_rfl
  exact (hw.self_of_nhds.2.2.2 w hmem hwe).le

assert_no_sorry IsMaterialProjectionOn
assert_no_sorry HasMaterialProjection
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_material_projection_tolerance
assert_no_sorry HasMaterialProjection.exists_relative_homotopy

end LeanGeometryTests.IlmanenMaterialProjection
