module

import LeanGeometry.Ilmanen1995.MaterialDiskImage
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMaterialDiskImage

open LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open TopologicalSpace

assert_no_sorry EmbeddedShrinkerChartAtlas.exists_disk_projection_alternative
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_literal_disk_projection_of_separation

-- For one fixed material comparison test every eligible disk with the same projection.
example {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∀ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
        (X : M → E) (B : Set M) (hB : B ⊆ U), Continuous X →
      let f := fun x : B ↦ (g.symm ⟨x.val, hB x.property⟩).val
      (∀ x, f x ∈ K) → (∀ x, dist (X x.val) (A.immersion (f x)) < ε) →
      ∃ π : B → A.manifold, Continuous π ∧
        (∀ x, X x.val - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x) →
          π x = f x) ∧
        ∀ e : OpenPartialHomeomorph A.manifold ℂ, e.target = ball 0 (9 / 4) →
          e.source ⊆ range f →
          let P := f ⁻¹' e.source
          (∀ x ∈ P, 2 < ‖e (f x)‖ →
            X x.val - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x)) →
          (∃ b ∈ Ioo (2 : ℝ) (9 / 4), ∀ x ∈ P, ‖e (f x)‖ ≤ 2 →
            ∀ y ∈ P, ‖e (f y)‖ = b →
              X x.val - X y.val ∉ TauCeti.normalSubspace IP A.immersion (f y)) →
          π '' P = e.source := by
  obtain ⟨ε, hε, h⟩ := A.exists_literal_disk_projection_of_separation (M := M) hK
  refine ⟨ε, hε, ?_⟩
  intro V U g X B hB hX f hk hd
  obtain ⟨H, hc, _, hf, _, him⟩ := h V U g X B hB hX hk hd
  exact ⟨fun x ↦ H (0, x), hc.comp (continuous_const.prodMk continuous_id),
    fun x hx ↦ hf x hx 0, fun e ht he hnorm hsep ↦ (him e ht he hnorm hsep).1⟩

end LeanGeometryTests.IlmanenMaterialDiskImage
