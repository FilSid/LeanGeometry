module

import LeanGeometry.Ilmanen1995.ProjectionRestriction
import Mathlib.Util.AssertNoSorry

/-! # The comparison on the interior agrees with the second endpoint -/

namespace LeanGeometryTests.IlmanenProjectionRestriction

open LeanGeometry.Ilmanen1995 Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E M T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace Plane M] [TopologicalSpace T] [ChartedSpace Plane T]

example {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O Q : Set E}
    (h : HasProjectedCut A X C O) {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    (hw : (W : Set T) = f ⁻¹' Qᶜ) (ho : O ⊆ Qᶜ)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O) :
    let B := X ⁻¹' C
    ∃ (e : Diffeomorph IP IP Y Z ∞) (H K : unitInterval × B → A.manifold),
      Continuous H ∧ Continuous K ∧ (∀ x, K (0, x) = H (1, x)) ∧
      (∀ x : B, IsLocalMin (fun z ↦ dist (X x.val) (A.immersion z)) (H (0, x))) ∧
      ∀ x : Y, ∀ hx : x.val ∈ B, f (e x).val = A.immersion (K (1, ⟨x.val, hx⟩)) := by
  intro B
  have hzw : (Z : Set T) ⊆ W := by rw [hz, hw]; exact preimage_mono ho
  obtain ⟨e, V, U, g, d, hB, hY, H, K, _, hc, hc', _, _, h0, _, hend, _, hm, he⟩ :=
    h.exists_restriction i hi hy hz hzw
  refine ⟨e, H, K, hc, hc', h0, hm, ?_⟩
  intro x hx
  rw [hend]
  exact (congrArg f (he x)).trans (hi _)

assert_no_sorry IsProjectedRestriction
assert_no_sorry HasProjectedCut.exists_restriction

-- A single choice simultaneously fixes the material interior identification,
-- the actual disk supports, and the small tracks on the entire closed cut.
example {A : EmbeddedShrinkerChartAtlas E} {X : M → E} {C O Q : Set E} {κ : ℝ}
    (h : HasSmallProjectedCut A X C O κ) {f : T → E} {W : Opens T}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, f (i z).val = A.immersion z)
    (hw : (W : Set T) = f ⁻¹' Qᶜ) (ho : O ⊆ Qᶜ)
    {Y : Opens M} {Z : Opens T} (hy : (Y : Set M) = X ⁻¹' O) (hz : (Z : Set T) = f ⁻¹' O) :
    let B := X ⁻¹' C
    ∃ (e : Diffeomorph IP IP Y Z ∞) (H K : unitInterval × B → A.manifold),
      IsProjectedRestriction A X C O (fun z ↦ (i z).val) Y (fun x ↦ (e x).val) ∧
      (∀ x : Y, dist (X x.val) (f (e x).val) < 2 * κ) ∧
      (∀ t x, dist (A.immersion (K (t, x))) (A.immersion (H (1, x))) < κ) ∧
      (∀ x : Y, ∀ hx : x.val ∈ B, f (e x).val = A.immersion (K (1, ⟨x.val, hx⟩))) ∧
      (∀ x : B, X x.val - A.immersion (H (0, x)) ∈
        TauCeti.normalSubspace IP A.immersion (H (0, x))) ∧
      (∀ t, range (fun x : B ↦ H (t, x)) = range (fun x : B ↦ H (0, x))) ∧
      ∃ (ι : Type) (D : ι → Opens A.manifold),
        Pairwise (Disjoint on fun j ↦ (D j : Set A.manifold)) ∧
        (∀ j, Nonempty (Diffeomorph IP IP (D j) CollaredRegion.modelDisk ∞)) ∧
        ∀ x, (∀ j, H (1, x) ∉ D j) → ∀ u, H (u, x) = H (1, x) := by
  intro B
  have hzw : (Z : Set T) ⊆ W := by rw [hz, hw]; exact preimage_mono ho
  obtain ⟨e, hsmall⟩ := h.exists_restriction i hi hy hz hzw
  have hr := hsmall.restriction
  have hd := hsmall.dist_lt (f := f) hi (by rw [hy]; exact preimage_mono h.projected.2.1)
  obtain ⟨_, _, _, _, _, _, H, K, _, _, _, _, _, h0, _, hend, _, he, _, _, hdiam, ⟨_, _, hwhole⟩,
    ⟨ι, _, _, _, D, hdis, hD, _, _, hfix⟩, hmin⟩ := hsmall
  refine ⟨e, H, K, hr, hd, ?_, ?_, ?_,
    fun t ↦ hwhole.2.1.range_eq (preimage_mono h.projected.2.1) (Subset.refl _) t 0,
    ι, D, hdis, fun j ↦ (hD j).2, hfix⟩
  · intro t x
    rw [← h0]
    exact hdiam _ _ _
  · intro x hx
    rw [hend]
    exact (congrArg f (he x)).trans (hi _)
  · intro x
    obtain ⟨_, _, _, _, _, hp⟩ := hmin x
    exact hp.self_of_nhds.2.2.1

assert_no_sorry IsSmallProjectedRestriction
assert_no_sorry IsSmallProjectedRestriction.restriction
assert_no_sorry IsSmallProjectedRestriction.dist_lt
assert_no_sorry HasSmallProjectedCut.exists_restriction

end LeanGeometryTests.IlmanenProjectionRestriction
