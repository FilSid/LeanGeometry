module

public import LeanGeometry.Ilmanen1995.NativeCoreNestedChordChildren

/-! # Consecutive ranks on a marked affine edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set

local notation "I" => Icc (0 : ℝ) 1

/-- An affine subsegment whose distinct endpoints are in the sorted
node set and whose open part contains no mark is exactly one consecutive
child. The positive or negative orientation gives the same entire
affine path after the indicated reflection. -/
public theorem markedAffineChild_eq_consecutive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b x y : E} (hxy : x ≠ y)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b)
    {T : Set E} (hX : x ∈ T) (hY : y ∈ T)
    (hAvoid : Disjoint (openSegment ℝ x y) T)
    {n : ℕ} {p : Fin (n+1) → ℝ} (hp : StrictMono p)
    (h₀ : p 0 = 0) (h₁ : p (Fin.last n) = 1)
    (hpT : range p = insert 0 (insert 1 {t ∈ I | lineMap a b t ∈ T})) :
    ∃ (j : Fin n) (rev : Bool), ∀ t : ℝ,
      lineMap x y t = lineMap a b (lineMap (p j.castSucc) (p j.succ) (if rev then 1-t else t)) := by
  have hNode {w : E} (hw : w ∈ segment ℝ a b) (hm : w ∈ T) :
      ∃ i, lineMap a b (p i) = w := by
    obtain ⟨s,hs,h⟩ := (segment_eq_image_lineMap ℝ a b).subset hw
    have hs' : s ∈ range p := hpT.symm ▸ mem_insert_of_mem _ (mem_insert_of_mem _ ⟨hs,h.symm ▸ hm⟩)
    obtain ⟨i,rfl⟩ := hs'
    exact ⟨i,h⟩
  obtain ⟨i,hi⟩ := hNode hx hX
  obtain ⟨j,hj⟩ := hNode hy hY
  have hConsec {i j : Fin (n+1)} (hij : i < j)
      (hF : Disjoint (openSegment ℝ (lineMap a b (p i)) (lineMap a b (p j))) T) :
      ∃ h : Fin n, h.castSucc = i ∧ h.succ = j := by
    let h : Fin n := ⟨i.val,by have := j.isLt; change i.val < j.val at hij; omega⟩
    refine ⟨h,Fin.ext rfl,?_⟩
    have hle : h.succ ≤ j := Nat.succ_le_of_lt hij
    apply le_antisymm hle
    by_contra! hlt
    have hm : p h.succ ∈ Ioo (p i) (p j) :=
      ⟨hp (show i.val < h.succ.val from Nat.lt_succ_self i.val),hp hlt⟩
    have hp₀ : 0 ≤ p i := h₀ ▸ hp.monotone (Fin.zero_le i)
    have hp₁ : p j ≤ 1 := h₁ ▸ hp.monotone (Fin.le_last j)
    have hm₀ := hp₀.trans_lt hm.1
    have hm₁ := hm.2.trans_le hp₁
    have hm' : p h.succ ∈ insert 0 (insert 1 {t ∈ I | lineMap a b t ∈ T}) :=
      hpT ▸ mem_range_self _
    have hMarked : lineMap a b (p h.succ) ∈ T :=
      ((mem_insert_iff.mp hm').resolve_left hm₀.ne' |>.resolve_left hm₁.ne).2
    have hGeom : lineMap a b (p h.succ) ∈
        openSegment ℝ (lineMap a b (p i)) (lineMap a b (p j)) := by
      rw [← image_openSegment ℝ,openSegment_eq_Ioo (hp hij)]
      exact mem_image_of_mem _ hm
    exact disjoint_left.mp hF hGeom hMarked
  have hn : i ≠ j := fun h ↦ hxy (hi.symm.trans (h ▸ hj))
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨q,hqi,hqj⟩ := hConsec h (hi.symm ▸ hj.symm ▸ hAvoid)
    refine ⟨q,false,fun t ↦ ?_⟩
    change lineMap x y t = lineMap a b (lineMap (p q.castSucc) (p q.succ) t)
    rw [hqi,hqj,(lineMap a b).apply_lineMap,hi,hj]
  · have hs : Disjoint (openSegment ℝ (lineMap a b (p j)) (lineMap a b (p i))) T := by
      rw [hj,hi,openSegment_symm]
      exact hAvoid
    obtain ⟨q,hqj,hqi⟩ := hConsec h hs
    refine ⟨q,true,fun t ↦ ?_⟩
    change lineMap x y t = lineMap a b (lineMap (p q.castSucc) (p q.succ) (1-t))
    rw [lineMap_apply_one_sub,hqi,hqj,(lineMap a b).apply_lineMap,hi,hj]

/-- The open child of an oriented marked edge avoids all physical marks
used in sorting its nodes. -/
public theorem consecutiveAffineChild_open_disjoint_marks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {T : Set E}
    {n : ℕ} {p : Fin (n+1) → ℝ} (hp : StrictMono p) (h₀ : p 0 = 0) (h₁ : p (Fin.last n) = 1)
    (hRange : range p = insert 0 (insert 1 {t ∈ I | lineMap a b t ∈ T})) (j : Fin n) :
    Disjoint (openSegment ℝ (lineMap a b (p j.castSucc)) (lineMap a b (p j.succ))) T := by
  rw [← image_openSegment ℝ,openSegment_eq_Ioo (hp Fin.castSucc_lt_succ)]
  refine disjoint_left.mpr ?_
  rintro _ ⟨s,hs,rfl⟩ hT
  have hI : s ∈ I :=
    ⟨(h₀ ▸ hp.monotone (Fin.zero_le j.castSucc)).trans hs.1.le,
      hs.2.le.trans (h₁ ▸ hp.monotone (Fin.le_last j.succ))⟩
  have hmem : s ∈ range p := hRange.symm ▸ mem_insert_of_mem _ (mem_insert_of_mem _ ⟨hI,hT⟩)
  exact disjoint_left.mp (orderedNodes_disjoint_openChild hp j) hmem hs

end LeanGeometry.Ilmanen1995
