module

import LeanGeometry.Ilmanen1995.MaterialFrontierChart
import Mathlib.Util.AssertNoSorry

/-! # Smooth half-plane charts for the open material cuts of Theorem 1(iii) -/

namespace LeanGeometryTests.IlmanenMaterialFrontierChart

open LeanGeometry.Ilmanen1995 Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {cap : E → ℝ} {H : ℕ → M → E} {f : N → E}
    {R : ℕ → ℝ} {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}

example (h : IsExcisedMaterialSequence Q cap H f R r K)
    (hH : ∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (H n)) (n : ℕ) :
    let Y := H n ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))
    ∀ p ∈ frontier Y, ∃ e : OpenPartialHomeomorph M Plane, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn IP IP ∞ e e.source ∧ ContMDiffOn IP IP ∞ e.symm e.target ∧
      ∀ x ∈ e.source, (x ∈ Y ↔ 0 < (e x).1) ∧ (x ∈ closure Y ↔ 0 ≤ (e x).1) ∧
        (x ∈ frontier Y ↔ (e x).1 = 0) :=
  h.exists_frontier_chart hH n

assert_no_sorry IsExcisedMaterialSequence.exists_frontier_chart

end LeanGeometryTests.IlmanenMaterialFrontierChart
