module

public import LeanGeometry.Ilmanen1995.AtlasGenusSeamExcision
import Mathlib.Tactic.Positivity

/-! # A global radius budget for disjoint chart disks

For the excisions in Ilmanen (1995), §4, pp. 24–25, fix the target padding
before specifying the desired sum of the merged radii. Indexing the disks
by their list positions retains every occurrence in the radius sum.
-/

namespace LeanGeometry.Ilmanen1995

open Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Fixed chart padding and arbitrarily small total radius after disjoint merging.
The input threshold may depend on the desired output budget. -/
public theorem exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2) (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target) :
    ∃ R : ℝ, 0 < R ∧ (∀ j, cthickening (2 * R) (K j) ⊆ (e j).target) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ balls : List (Fin m × E2 × ℝ),
        (∀ b ∈ balls, 0 ≤ b.2.2 ∧ closedBall b.2.1 b.2.2 ⊆ K b.1) →
        (balls.map (fun b ↦ b.2.2)).sum < η →
        ∃ l' : List (Fin m × E2 × ℝ),
          (∀ b ∈ l', 0 < b.2.2 ∧ b.2.2 < R ∧ (closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty ∧
            closedBall b.2.1 b.2.2 ⊆ (e b.1).target) ∧
          l'.Pairwise (fun a b ↦ Disjoint ((e a.1).symm '' closedBall a.2.1 a.2.2)
            ((e b.1).symm '' closedBall b.2.1 b.2.2)) ∧
          (⋃ b ∈ balls, (e b.1).symm '' closedBall b.2.1 b.2.2) ⊆
            (⋃ b ∈ l', (e b.1).symm '' closedBall b.2.1 b.2.2) ∧
          (l'.map (fun b ↦ b.2.2)).sum < ε := by
  obtain ⟨R, _, hR, _, hpad, _⟩ :=
    exists_pairwise_disjoint_locally_tiny_multiChart_closedBalls_cover
      e he_smooth he_symm_smooth K hK_comp hK_sub
  obtain ⟨η₀, L, hη₀, hL, hmerge⟩ := exists_pairwise_disjoint_multiChart_closedBalls_cover
    e he_smooth he_symm_smooth K hK_comp hK_sub
  refine ⟨R, hR, hpad, ?_⟩
  intro ε hε
  have hLp : 0 < L ^ m := pow_pos (lt_of_lt_of_le (by norm_num) hL) _
  let η := min η₀ (min R ε / L ^ m)
  have hη : 0 < η := lt_min hη₀ (div_pos (lt_min hR hε) hLp)
  have hbound : L ^ m * η ≤ min R ε :=
    (le_div_iff₀' hLp).mp (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  intro balls hvalid hsum
  obtain ⟨l', hmem, hpw, hcover, htotal⟩ :=
    hmerge η hη (min_le_left _ _) balls hvalid hsum
  obtain ⟨hsmall, hbudget⟩ := lt_min_iff.mp (htotal.trans_le hbound)
  refine ⟨l', ?_, hpw, hcover, hbudget⟩
  intro b hb
  have hle : b.2.2 ≤ (l'.map (fun x ↦ x.2.2)).sum := by
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (hmem a ha).1.le
  exact ⟨(hmem b hb).1, hle.trans_lt hsmall, (hmem b hb).2⟩

/-- Use the actual positions in a merged list as disk labels. No conversion
to a set of disk data is needed for the sum or the pairwise condition. -/
public theorem indexed_multiChart_closedBalls_cover
    {Y : Type*} [TopologicalSpace Y] {m : ℕ} {e : Fin m → OpenPartialHomeomorph Y E2}
    {K : Fin m → Set E2} {R ε : ℝ} (balls l' : List (Fin m × E2 × ℝ))
    (hmem : ∀ b ∈ l', 0 < b.2.2 ∧ b.2.2 < R ∧ (closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty ∧
      closedBall b.2.1 b.2.2 ⊆ (e b.1).target)
    (hpw : l'.Pairwise (fun a b ↦ Disjoint ((e a.1).symm '' closedBall a.2.1 a.2.2)
      ((e b.1).symm '' closedBall b.2.1 b.2.2)))
    (hcover : (⋃ b ∈ balls, (e b.1).symm '' closedBall b.2.1 b.2.2) ⊆
      (⋃ b ∈ l', (e b.1).symm '' closedBall b.2.1 b.2.2))
    (hsum : (l'.map (fun b ↦ b.2.2)).sum < ε) :
    (∀ i : Fin l'.length, 0 < l'[i].2.2 ∧ l'[i].2.2 < R ∧
      (closedBall l'[i].2.1 l'[i].2.2 ∩ K l'[i].1).Nonempty ∧
      closedBall l'[i].2.1 l'[i].2.2 ⊆ (e l'[i].1).target) ∧
    (∀ i j : Fin l'.length, i ≠ j → Disjoint
      ((e l'[i].1).symm '' closedBall l'[i].2.1 l'[i].2.2)
      ((e l'[j].1).symm '' closedBall l'[j].2.1 l'[j].2.2)) ∧
    (⋃ b ∈ balls, (e b.1).symm '' closedBall b.2.1 b.2.2) ⊆
      (⋃ i : Fin l'.length, (e l'[i].1).symm '' closedBall l'[i].2.1 l'[i].2.2) ∧
    ∑ i : Fin l'.length, l'[i].2.2 < ε := by
  refine ⟨fun i ↦ hmem _ (List.getElem_mem i.isLt), ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.mp hpw i j h
    · exact (List.pairwise_iff_get.mp hpw j i h).symm
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact mem_iUnion.mpr ⟨i, hxb⟩
  · have he := List.map_ofFn (f := l'.get) (g := fun b ↦ b.2.2)
    rw [List.ofFn_get] at he
    rw [he, List.sum_ofFn] at hsum
    exact hsum

end LeanGeometry.Ilmanen1995
