module

import LeanGeometry.Ilmanen1995.ShortDiskCover
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenShortDiskCover

open LeanGeometry.Ilmanen1995.CollaredRegion
open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

assert_no_sorry HasShortDiskCover
assert_no_sorry exists_short_disk_cover

-- Cover the whole input by disjoint open disks with individual tolerances.
-- Any point of the input in one of the disks is in its model core.
example {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y]
    [IsManifold IP ∞ Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he : ∀ j, ContMDiffOn IP I2 ∞ (e j) (e j).source)
    (he' : ∀ j, ContMDiffOn I2 IP ∞ (e j).symm (e j).target)
    (Z : Fin m → Set E2) (hZ : ∀ j, IsCompact (Z j)) (ht : ∀ j, Z j ⊆ (e j).target)
    (G : Y → E) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (j : ι → Fin m) (c : ι → E2) (r : ι → ℝ),
      (∀ i, 0 ≤ r i ∧ closedBall (c i) (r i) ⊆ Z (j i)) → (∑ i, r i) < δ →
      let W := ⋃ i, (e (j i)).symm '' closedBall (c i) (r i)
      ∃ (α : Type) (_ : Fintype α) (a : α → OpenPartialHomeomorph Y ℂ) (d : α → ℝ),
        Pairwise (Disjoint on fun i ↦ (a i).source) ∧ (∑ i, d i) < η ∧
        ∀ y ∈ W, ∃ i, y ∈ (a i).source ∧ ‖a i y‖ ≤ 1 ∧
          ∀ z ∈ (a i).source, dist (G y) (G z) ≤ d i := by
  obtain ⟨δ, hδ, h⟩ := exists_short_disk_cover e he he' Z hZ ht G hG hη
  refine ⟨δ, hδ, ?_⟩
  intro ι _ j c r hv hr W
  obtain ⟨α, _, T, a, d, ht⟩ := h ι j c r hv hr W le_rfl
  refine ⟨α, inferInstance, a, d, ?_, ht.total, ?_⟩
  · intro i j hij
    change Disjoint (a i).source (a j).source
    rw [ht.source, ht.source]
    exact ht.disjoint hij
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht.cover hy)
  refine ⟨i, ?_⟩
  rw [ht.source]
  exact ⟨hi, ht.core i y hi hy, ht.diameter i y hi⟩

end LeanGeometryTests.IlmanenShortDiskCover
