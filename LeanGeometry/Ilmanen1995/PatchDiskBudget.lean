module

public import LeanGeometry.Ilmanen1995.GlobalChartSeamBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Merging the disks of a finite system of chart patches

For the cuts in Ilmanen (1995), §4, pp. 24–25, choose the admissible sum
per patch after fixing the number of patches. Concatenating the original
lists preserves repeated occurrences in the input to the global merge.
-/

namespace LeanGeometry.Ilmanen1995

open Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem sum_flatMap_le_length_mul {α β : Type*} (l : List α)
    (g : α → List β) (f : β → ℝ) {b : ℝ} (h : ∀ x, ((g x).map f).sum ≤ b) :
    ((l.flatMap g).map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ b]
    exact add_le_add (h x) ih

/-- A common per-patch budget gives disjoint chart disks of small total
radius. The same larger coordinate radius `R` fits around every new center
and is fixed before specifying the number of patches. -/
public theorem exists_patch_disk_budget
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2) (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target) :
    ∃ R : ℝ, 0 < R ∧ (∀ j, cthickening (2 * R) (K j) ⊆ (e j).target) ∧
      ∀ ε : ℝ, 0 < ε → ∀ n : Fin m → ℕ, ∃ b : ℝ, 0 < b ∧
        ∀ B : ∀ j, Fin (n j) → List (E2 × ℝ),
          (∀ j α, ∀ p ∈ B j α, 0 ≤ p.2 ∧ closedBall p.1 p.2 ⊆ K j) →
          (∀ j α, ((B j α).map Prod.snd).sum ≤ b) →
          ∃ l : List (Fin m × E2 × ℝ),
            (∀ p ∈ l, 0 < p.2.2 ∧ p.2.2 < R ∧ (closedBall p.2.1 p.2.2 ∩ K p.1).Nonempty ∧
              closedBall p.2.1 R ⊆ (e p.1).target) ∧
            l.Pairwise (fun p q ↦ Disjoint ((e p.1).symm '' closedBall p.2.1 p.2.2)
              ((e q.1).symm '' closedBall q.2.1 q.2.2)) ∧
            (∀ j α, ∀ p ∈ B j α, (e j).symm '' closedBall p.1 p.2 ⊆
              ⋃ q ∈ l, (e q.1).symm '' closedBall q.2.1 q.2.2) ∧
            (l.map (fun p ↦ p.2.2)).sum < ε := by
  obtain ⟨R, hR, hpad, hmerge⟩ :=
    exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover
      e he_smooth he_symm_smooth K hK_comp hK_sub
  refine ⟨R, hR, hpad, ?_⟩
  intro ε hε n
  obtain ⟨η, hη, hglobal⟩ := hmerge ε hε
  let patches := (Finset.univ : Finset (Σ j, Fin (n j))).toList
  let b := η / (patches.length + 1 : ℝ)
  have hb : 0 < b := div_pos hη (by positivity)
  refine ⟨b, hb, ?_⟩
  intro B hB hsum
  let g (a : Σ j, Fin (n j)) := (B a.1 a.2).map fun p ↦ (a.1, p)
  let balls := patches.flatMap g
  have hvalid : ∀ p ∈ balls, 0 ≤ p.2.2 ∧ closedBall p.2.1 p.2.2 ⊆ K p.1 := by
    intro p hp
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact hB a.1 a.2 q hq
  have htotal : (balls.map (fun p ↦ p.2.2)).sum < η := by
    calc
      _ ≤ patches.length * b := by
        refine sum_flatMap_le_length_mul patches g _ fun a ↦ ?_
        unfold g
        rw [List.map_map]
        exact hsum a.1 a.2
      _ < (patches.length + 1 : ℝ) * b := mul_lt_mul_of_pos_right (lt_add_one _) hb
      _ = η := mul_div_cancel₀ η (by positivity : (patches.length + 1 : ℝ) ≠ 0)
  obtain ⟨l, hmem, hpw, hcover, hbudget⟩ := hglobal balls hvalid htotal
  refine ⟨l, ?_, hpw, ?_, hbudget⟩
  · intro p hp
    obtain ⟨hpos, hlt, hmeet, _⟩ := hmem p hp
    refine ⟨hpos, hlt, hmeet, ?_⟩
    obtain ⟨z, hz, hzK⟩ := hmeet
    intro x hx
    apply hpad _
    apply closedBall_subset_cthickening hzK
    apply mem_closedBall.mpr
    exact (dist_triangle x p.2.1 z).trans (by
      linarith only [mem_closedBall.mp hx, mem_closedBall.mp hz, dist_comm z p.2.1, hlt])
  · intro j α p hp
    have hmem' : (j, p) ∈ balls := List.mem_flatMap.mpr
      ⟨⟨j, α⟩, Finset.mem_toList.mpr (Finset.mem_univ _), List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    exact fun _ hx ↦ hcover (mem_iUnion₂.mpr ⟨(j, p), hmem', hx⟩)

end LeanGeometry.Ilmanen1995
