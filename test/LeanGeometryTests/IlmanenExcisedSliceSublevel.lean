module

import LeanGeometry.Ilmanen1995.ExcisedSliceSublevel
import LeanGeometry.Ilmanen1995.NativeFlowCharts
import Mathlib.Util.AssertNoSorry

/-! # Compact and open excised material slices -/

namespace LeanGeometryTests.IlmanenExcisedSliceSublevel

open LeanGeometry.Ilmanen1995 Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example [ProperSpace E] {F : M → E} (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (hp : IsProperMap F)
    (s : Finset E) {R : ℝ} {r : E → ℝ} (hR : 0 < R) (hr : ∀ q ∈ s, 0 < r q)
    (hinside : ∀ q ∈ s, closedBall q (r q) ⊆ ball 0 R)
    (hdisj : (s : Set E).PairwiseDisjoint (fun q ↦ closedBall q (r q)))
    (hout : ∀ x, dist (F x) 0 ^ 2 = R ^ 2 → mvfderiv IP (fun z ↦ dist (F z) 0 ^ 2) x ≠ 0)
    (hin : ∀ q ∈ s, ∀ x, dist (F x) q ^ 2 = r q ^ 2 →
      mvfderiv IP (fun z ↦ dist (F z) q ^ 2) x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M ∞,
      P.carrier = F ⁻¹' (closedBall 0 R \ ⋃ q ∈ s, ball q (r q)) ∧
      P.carrier \ P.ambientBoundary = F ⁻¹' (ball 0 R \ ⋃ q ∈ s, closedBall q (r q)) :=
  exists_compactSmoothSubsurface_of_regular_excisedSlice hF hp s hR hr hinside hdisj hout hin

-- With no active centers, an actual time slice recovers precisely the open ball.
example [FiniteDimensional ℝ E] {I : Set ℝ} {F : ℝ × M → E}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hp : ∀ t ∈ I, IsProperMap (fun x ↦ F (t, x))) {t : ℝ} (ht : t ∈ I)
    {R : ℝ} (hR : 0 < R) (hout : ∀ x, dist (F (t, x)) 0 ^ 2 = R ^ 2 →
      mvfderiv IP (fun z ↦ dist (F (t, z)) 0 ^ 2) x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M ∞,
      P.carrier = (fun x ↦ F (t, x)) ⁻¹' closedBall 0 R ∧
      P.carrier \ P.ambientBoundary = (fun x ↦ F (t, x)) ⁻¹' ball 0 R := by
  simpa only [Finset.coe_empty, biUnion_empty, sdiff_empty] using
    exists_compactSmoothSubsurface_of_regular_excisedSlice
      (contMDiff_nativeFlowSlice hF t ht) (hp t ht) ∅ (r := fun _ ↦ 0)
      hR (by simp) (by simp) (by simp) hout (by simp)

assert_no_sorry exists_compactSmoothSubsurface_of_regular_excisedSlice

end LeanGeometryTests.IlmanenExcisedSliceSublevel
