module

import LeanGeometry.Ilmanen1995.MergedProjection
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMergedProjection

open LeanGeometry.Ilmanen1995
open Metric Set TopologicalSpace
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry HasMergedProjectionDisks
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_merged_projection_tolerance
assert_no_sorry HasMergedProjectionDisks.material_image

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} {η : ℝ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

example (hK : IsCompact K) (hη : 0 < η) :
    ∃ δ > 0, ∀ {V : Opens A.manifold} {F : A.manifold → E} {ι : Type} [Fintype ι]
        {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
        {H : unitInterval × V → A.manifold} {U : Opens M},
      (V : Set A.manifold) ⊆ K → (∑ i, L * s i) < δ →
      IsCoveredProjection A F V T s b L H → ∀ g : Diffeomorph IP IP V U ∞,
      ∃ (α : Type) (_ : Fintype α) (P : α → Opens A.manifold) (d : α → ℝ),
        (∑ j, d j) < η ∧ (∀ i, ∃ j, T i ≤ P j) ∧
        ∀ j, P j ≤ V → ∀ t, (fun x : U ↦ H (t, g.symm x)) ''
          ((fun x : U ↦ (g.symm x).val) ⁻¹' (P j : Set A.manifold)) = P j := by
  obtain ⟨δ, hδ, h⟩ := A.exists_merged_projection_tolerance hK hη
  refine ⟨δ, hδ, ?_⟩
  intro V F ι _ T s b L H U hsub hsum hp g
  obtain ⟨α, _, P, d, τ, hm⟩ := h hsub hsum hp
  obtain ⟨_, _, hc, _⟩ := hm.cover
  refine ⟨α, inferInstance, P, d, hc.total, fun i ↦ ⟨τ i, hm.sub i⟩, ?_⟩
  intro j hj t
  obtain ⟨he, ht, _⟩ := hm.material_image hp g j hj
  exact (ht t).trans he

end LeanGeometryTests.IlmanenMergedProjection
