module

import LeanGeometry.Ilmanen1995.ExcisedComparisonDomain
import LeanGeometry.Ilmanen1995.DisjointLevelAdjustments
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Apply disjoint level adjustments and return to the original material manifold -/

namespace LeanGeometryTests.IlmanenExcisedComparisonDomain

open LeanGeometry.Ilmanen1995 Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M₀ : Type} {M N E : Type*}
    [TopologicalSpace M₀] [ChartedSpace Plane M₀]
    [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N]
    [NormedAddCommGroup E] {Q Z : Set E} {a b δ R : ℝ}
    {V : Opens N} {U : Opens M₀}

-- The comparison is on a small model of the material manifold. Its pullback
-- identifies the full cut on the original surface at the same radii.
example
    {cap r : E → ℝ} {X : M → E} {G F : N → E} (m : Diffeomorph IP IP M₀ M ∞)
    (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (d : Diffeomorph IP IP V U ∞) (hd : ∀ y : V, F y.val = (X ∘ m) (d y).val)
    (hV : G ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ⊆ V)
    (hU : (X ∘ m) ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ⊆ U)
    (hX : Continuous X) (hG : Continuous G)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph IP IP N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      ∀ x ∈ V, F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph IP IP N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      ∀ x ∈ V, F (e x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q)) :
    OpenPartsDiffeomorphic (X ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
      (G ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q))) := by
  obtain ⟨e, hfix, _, _, hmatch⟩ := h.exists_diffeomorph_matching_excisedSlice
    hR hr G F houterV hinnerV houter hinner
  have hfix' (x : N) (hx : x ∉ V) : e x = x ∧ e.symm x = x :=
    hfix x (mt (houterV x) hx) (fun q hq ↦ mt (hinnerV q hq x) hx)
  have hA : IsOpen (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
    rw [h.sdiff_biUnion (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le))
      (fun q hq ↦ closedBall_subset_closedBall (by linarith [(hr q hq).2, h.width_pos]))]
    exact isOpen_ball.sdiff (h.finite.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  exact (OpenPartsDiffeomorphic.preimage_comp_diffeomorph m (hA.preimage hX)).trans
    (OpenPartsDiffeomorphic.of_adjustment d e hd hV hU hfix' hmatch
      (hX.comp m.continuous) hG hA)

assert_no_sorry OpenPartsDiffeomorphic.of_adjustment
assert_no_sorry OpenPartsDiffeomorphic.preimage_comp_diffeomorph

end LeanGeometryTests.IlmanenExcisedComparisonDomain
