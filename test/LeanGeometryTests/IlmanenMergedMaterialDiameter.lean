module

import LeanGeometry.Ilmanen1995.MergedMaterialDiameter
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

namespace LeanGeometryTests.IlmanenMergedMaterialDiameter

open LeanGeometry.Ilmanen1995
open Function Metric Set TopologicalSpace
open scoped Classical ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι α : Type} {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ} {c : ι → E}
    {ρ η : ℝ} {H : unitInterval × V → A.manifold}
    [Fintype α] {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}

assert_no_sorry HasMergedProjectionDisks.subset_of_meets
assert_no_sorry HasMergedProjectionDisks.material_diameter
assert_no_sorry HasMergedProjectionDisks.material_balls

example [Fintype ι] {K : Set E} (hV : A.immersion ⁻¹' thickening (2 * η) K ⊆ V)
    (hclose : ∀ x ∈ V, dist (F x) (A.immersion x) < η) (htot : (∑ i, 2 * s i) < η)
    (h : HasMergedProjectionDisks A V T H P d τ η)
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hF : ContMDiffOn IP 𝓘(ℝ, E) ∞ F V)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, ∀ y ∈ T i, F y ∈ ball (c i) (s i))
    (hv : ∀ γ : ℝ → A.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
      (∀ i, γ u ∉ T i) → ‖deriv (F ∘ γ) u - deriv (A.immersion ∘ γ) u‖ ≤
        2 * ρ * ‖deriv (A.immersion ∘ γ) u‖) :
    ∃ (w : α → E) (r : α → ℝ), (∑ j, 2 * r j) < 8 * η ∧
      ∀ j, (∃ y ∈ P j, y ∈ V ∧ F y ∈ K) →
        P j ≤ V ∧ ∀ z ∈ P j, F z ∈ ball (w j) (r j) := by
  obtain ⟨w, r, _, hr, hb⟩ := h.material_balls hρ hF hs ht hv
  refine ⟨w, r, by linarith only [hr, htot], ?_⟩
  intro j hj
  have hj' := h.subset_of_meets hV hclose j hj
  exact ⟨hj', hb j hj'⟩

end LeanGeometryTests.IlmanenMergedMaterialDiameter
