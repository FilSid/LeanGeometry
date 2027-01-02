module

import LeanGeometry.Ilmanen1995.MaterialCutFamily
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMaterialCutFamily

open LeanGeometry.Ilmanen1995
open Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry HasWholeMaterialDisks
assert_no_sorry HasWholeMaterialDisks.mono
assert_no_sorry HasWholeMaterialDisks.relative
assert_no_sorry HasWholeMaterialDisks.range_eq
assert_no_sorry HasMergedProjectionDisks.mono
assert_no_sorry HasMergedProjectionDisks.hasWholeMaterialDisks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {V : Opens A.manifold}
    {X : M → E} {C O : Set E} {η : ℝ}
    {ι α : Type} [Fintype α] {F : A.manifold → E}
    {T : ι → Opens A.manifold} {s : ι → ℝ} {b : ι → A.manifold} {L : ℝ}
    {H : unitInterval × V → A.manifold} {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}

/-- Recover the full images of both cuts from time zero, using only the
original obstacle family and the merged projection. -/
theorem both_raw_images (h : HasMergedProjectionDisks A V T H P d τ η)
    (hp : IsCoveredProjection A F V T s b L H) (g : Diffeomorph IP IP V U ∞)
    (he : ∀ y : V, F y.val = X (g y).val) (hB : X ⁻¹' C ⊆ U)
    (hC : IsClosed C) (hO : IsOpen O) (hOC : O ⊆ C)
    (hactive : ∀ j, (∃ y ∈ P j, y ∈ V ∧ F y ∈ C) → P j ≤ V)
    {c : α → E} {r : α → ℝ}
    (hav : ∀ z ∈ C \ O, ∀ j, z ∉ closedBall (c j) (r j))
    (hball : ∀ j, P j ≤ V → ∀ y ∈ P j, F y ∈ ball (c j) (r j))
    (hr : ∀ j, 0 < r j) (hsum : (∑ j, 2 * r j) < η)
    (hemb : ∀ j, P j ≤ V → IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : P j ↦ A.immersion y.val)) :
    let f := fun x : X ⁻¹' C ↦ g.symm ⟨x.val, hB x.property⟩
    let i := fun x : X ⁻¹' O ↦ (⟨x.val, hOC x.property⟩ : X ⁻¹' C)
    let π := fun x ↦ H (0, f x)
    range π = range (fun x ↦ (f x).val) ∧
    range (π ∘ i) = range (fun x ↦ (f (i x)).val) ∧
    ∀ x : X ⁻¹' C, X x.val ∉ O → π x = (f x).val := by
  intro f i π
  have hd := h.hasWholeMaterialDisks hp g he hB hC hO hOC hactive (t := Finset.univ)
    (fun z hz j _ ↦ hav z hz j) (fun j hj y hy ↦ ⟨Finset.mem_univ _, hball j hj y hy⟩)
    (fun j ↦ (hr j).le) hsum hemb
  have hd' := hd.mono (le_max_left η 1)
  refine ⟨(hd'.range_eq (preimage_mono hOC) (Subset.refl _) 0 1).trans ?_,
    (hd.range_eq (Subset.refl _) (preimage_mono hOC) 0 1).trans ?_,
    fun x hx ↦ (hd.relative x hx 0).trans (hp.one (f x))⟩
  · exact congrArg range (funext fun x ↦ hp.one (f x))
  · exact congrArg range (funext fun x ↦ hp.one (f (i x)))

assert_no_sorry both_raw_images

end LeanGeometryTests.IlmanenMaterialCutFamily
