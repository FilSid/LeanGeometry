module

import LeanGeometry.Ilmanen1995.PatchDiskBudget
import Mathlib.Util.AssertNoSorry

/-! # Indexed disjoint disks covering a list specified only by membership -/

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
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ n : Fin m → ℕ, ∃ b : ℝ, 0 < b ∧
      ∀ B : ∀ j, Fin (n j) → List (E2 × ℝ),
        (∀ j α, ∀ p ∈ B j α, 0 ≤ p.2 ∧ closedBall p.1 p.2 ⊆ K j) →
        (∀ j α, ((B j α).map Prod.snd).sum ≤ b) →
        ∀ balls : List (Fin m × E2 × ℝ),
          (∀ p, p ∈ balls ↔ ∃ j α, p.1 = j ∧ p.2 ∈ B j α) →
          ∃ l : List (Fin m × E2 × ℝ),
            (∀ i : Fin l.length, 0 < l[i].2.2 ∧ l[i].2.2 < R ∧
              closedBall l[i].2.1 R ⊆ (e l[i].1).target) ∧
            (∀ i j : Fin l.length, i ≠ j → Disjoint
              ((e l[i].1).symm '' closedBall l[i].2.1 l[i].2.2)
              ((e l[j].1).symm '' closedBall l[j].2.1 l[j].2.2)) ∧
            (⋃ p ∈ balls, (e p.1).symm '' closedBall p.2.1 p.2.2) ⊆
              (⋃ i : Fin l.length, (e l[i].1).symm '' closedBall l[i].2.1 l[i].2.2) ∧
            ∑ i : Fin l.length, l[i].2.2 < ε := by
  obtain ⟨R, hR, _, hbudget⟩ := exists_patch_disk_budget e he hi K hc hs
  refine ⟨R, hR, ?_⟩
  intro ε hε n
  obtain ⟨b, hb, hmerge⟩ := hbudget ε hε n
  refine ⟨b, hb, ?_⟩
  intro B hB hsum balls hballs_mem
  obtain ⟨l, hmem, hpw, hcover, htotal⟩ := hmerge B hB hsum
  have hsub : (⋃ p ∈ balls, (e p.1).symm '' closedBall p.2.1 p.2.2) ⊆
      ⋃ p ∈ l, (e p.1).symm '' closedBall p.2.1 p.2.2 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, α, rfl, hp'⟩ := (hballs_mem p).mp hp
    exact hcover _ α p.2 hp' hxp
  obtain ⟨hidx, hpairs, hcov, hrad⟩ := indexed_multiChart_closedBalls_cover
    (K := K) (R := R) balls l (fun p hp ↦ by
      obtain ⟨hpos, hlt, hmeet, hpad⟩ := hmem p hp
      exact ⟨hpos, hlt, hmeet, (closedBall_subset_closedBall hlt.le).trans hpad⟩)
    hpw hsub htotal
  refine ⟨l, ?_, hpairs, hcov, hrad⟩
  intro i
  exact ⟨(hidx i).1, (hidx i).2.1, (hmem _ (List.getElem_mem i.isLt)).2.2.2⟩

assert_no_sorry LeanGeometry.Ilmanen1995.exists_patch_disk_budget
