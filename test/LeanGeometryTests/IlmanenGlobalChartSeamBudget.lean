module

import LeanGeometry.Ilmanen1995.GlobalChartSeamBudget
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! # Disjoint indexed disks with room around every merged center -/

open LeanGeometry.Ilmanen1995 Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

example {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (hi : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2) (hc : ∀ j, IsCompact (K j)) (hs : ∀ j, K j ⊆ (e j).target) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ balls : List (Fin m × E2 × ℝ),
        (∀ b ∈ balls, 0 ≤ b.2.2 ∧ closedBall b.2.1 b.2.2 ⊆ K b.1) →
        (balls.map (fun b ↦ b.2.2)).sum < η →
        ∃ l : List (Fin m × E2 × ℝ),
          (∀ i : Fin l.length, 0 < l[i].2.2 ∧ l[i].2.2 < R ∧
            closedBall l[i].2.1 R ⊆ (e l[i].1).target) ∧
          (∀ i j : Fin l.length, i ≠ j → Disjoint
            ((e l[i].1).symm '' closedBall l[i].2.1 l[i].2.2)
            ((e l[j].1).symm '' closedBall l[j].2.1 l[j].2.2)) ∧
          (⋃ b ∈ balls, (e b.1).symm '' closedBall b.2.1 b.2.2) ⊆
            (⋃ i : Fin l.length, (e l[i].1).symm '' closedBall l[i].2.1 l[i].2.2) ∧
          ∑ i : Fin l.length, l[i].2.2 < ε := by
  obtain ⟨R, hR, hpad, hmerge⟩ :=
    exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover e he hi K hc hs
  refine ⟨R, hR, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hcut⟩ := hmerge ε hε
  refine ⟨η, hη, ?_⟩
  intro balls hballs hsum
  obtain ⟨l, hm, hp, hu, ht⟩ := hcut balls hballs hsum
  obtain ⟨hmem, hpw, hcover, htotal⟩ :=
    indexed_multiChart_closedBalls_cover balls l hm hp hu ht
  refine ⟨l, ?_, hpw, hcover, htotal⟩
  intro i
  obtain ⟨hpos, hlt, ⟨z, hz, hzK⟩, _⟩ := hmem i
  refine ⟨hpos, hlt, ?_⟩
  intro x hx
  apply hpad _
  apply closedBall_subset_cthickening hzK
  apply mem_closedBall.mpr
  exact (dist_triangle x l[i].2.1 z).trans (by
    linarith only [mem_closedBall.mp hx, mem_closedBall.mp hz, dist_comm z l[i].2.1, hlt])

assert_no_sorry LeanGeometry.Ilmanen1995.exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover
assert_no_sorry LeanGeometry.Ilmanen1995.indexed_multiChart_closedBalls_cover
