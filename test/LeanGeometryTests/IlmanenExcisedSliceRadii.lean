module

import LeanGeometry.Ilmanen1995.ExcisedSliceRadii
import Mathlib.Util.AssertNoSorry

/-! # The same sphere cuts the material and limiting surfaces -/

open LeanGeometry.Ilmanen1995 Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

example {M N E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [TopologicalSpace N] [SecondCountableTopology N] [ChartedSpace Plane N] [IsManifold IP ∞ N]
    {F : M → E} {G : N → E} (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (y : E) {ι : Type*} (t : Finset ι) (c : ι → E) (s : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hs : ∀ j ∈ t, 0 ≤ s j)
    (hsum : ∑ j ∈ t, 2 * s j < b - a) :
    ∃ r ∈ Ioo a b,
      (∀ j ∈ t, Disjoint (Metric.sphere y r) (Metric.closedBall (c j) (s j))) ∧
      (∀ x, dist (F x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (F z) y ^ 2) x ≠ 0) ∧
      (∀ x, dist (G x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (G z) y ^ 2) x ≠ 0) :=
  exists_regular_radius_avoiding_closedBalls (hF.of_le (by simp)) (hG.of_le (by simp))
    y t c s ha hs hsum

assert_no_sorry LeanGeometry.Ilmanen1995.exists_regular_radius_avoiding_closedBalls
