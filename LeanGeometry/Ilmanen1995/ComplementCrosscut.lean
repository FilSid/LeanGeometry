module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-! # A proper crosscut between complementary components

A shortest segment between a compact hole and the rest of the closed
complement has both endpoints on the frontier and its open interior in
the actual domain. Adding this segment to the complement merges its two
endpoint components.
-/

namespace LeanGeometry.Ilmanen1995

open Set Metric Topology
open scoped Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- Disjoint nonempty compact and closed sets admit a positive minimizing
distance pair. The closed set can be unbounded. -/
public theorem exists_dist_minimizing_pair_of_isCompact_isClosed
    {A B : Set E} (hA : IsCompact A) (hB : IsClosed B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hAB : Disjoint A B) :
    ∃ p ∈ A, ∃ q ∈ B, p ≠ q ∧ ∀ p' ∈ A, ∀ q' ∈ B, dist p q ≤ dist p' q' := by
  obtain ⟨p,hp,hmin⟩ := hA.exists_isMinOn ha (continuous_infDist_pt (s := B)).continuousOn
  obtain ⟨q,hq,hpq⟩ := hB.exists_infDist_eq_dist hb p
  exact ⟨p,hp,q,hq,fun h ↦ disjoint_left.mp hAB hp (h ▸ hq),
    fun p' hp' q' hq' ↦ hpq ▸ (hmin hp').trans (infDist_le_dist_of_mem hq')⟩

/-- The minimizing segment is a genuine proper embedded crosscut of the
open complement. Its two endpoints are the only points on the closed
complement, and both belong to the frontier of the domain. -/
public theorem exists_proper_segment_crosscut_of_closed_complement_parts
    {A B : Set E} (hA : IsCompact A) (hB : IsClosed B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hAB : Disjoint A B) :
    let U := (A ∪ B)ᶜ
    ∃ p ∈ A ∩ frontier U, ∃ q ∈ B ∩ frontier U, p ≠ q ∧
      openSegment ℝ p q ⊆ U ∧ segment ℝ p q ∩ Uᶜ = {p,q} ∧
      IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) ∧
      IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) := by
  intro U
  obtain ⟨p,hp,q,hq,hne,hmin⟩ :=
    exists_dist_minimizing_pair_of_isCompact_isClosed hA hB ha hb hAB
  have hd : 0 < dist p q := dist_pos.mpr hne
  have hInside : openSegment ℝ p q ⊆ U := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    rintro (h | h)
    · have hlt : dist (AffineMap.lineMap p q t) q < dist p q := by
        rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)]
        exact (mul_lt_mul_of_pos_right (by linarith [ht.1]) hd).trans_eq (one_mul _)
      exact hlt.not_ge (hmin _ h _ hq)
    · have hlt : dist p (AffineMap.lineMap p q t) < dist p q := by
        rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (mul_lt_mul_of_pos_right ht.2 hd).trans_eq (one_mul _)
      exact hlt.not_ge (hmin _ hp _ h)
  have hArcCl : segment ℝ p q ⊆ closure U := by
    rw [← closure_openSegment]
    exact closure_mono hInside
  have hAtFront (z : E) (hz : z ∈ segment ℝ p q) (hz' : z ∈ A ∪ B) : z ∈ frontier U :=
    ⟨hArcCl hz,fun h ↦ (interior_subset h : z ∈ U) hz'⟩
  have hClosed : IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) := by
    let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (AffineMap.lineMap_continuous.comp continuous_subtype_val).isClosedEmbedding
      ((AffineMap.lineMap_injective ℝ hne).comp Subtype.val_injective)
  refine ⟨p,⟨hp,hAtFront p (left_mem_segment ℝ p q) (Or.inl hp)⟩,
    q,⟨hq,hAtFront q (right_mem_segment ℝ p q) (Or.inr hq)⟩,hne,hInside,?_,hClosed,hClosed.isProperMap⟩
  refine subset_antisymm ?_ ?_
  · rintro z ⟨hz,hout⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
    exact (hout (hInside (openSegment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ ht'))).elim
  · intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨left_mem_segment ℝ _ _,fun h ↦ h (Or.inl hp)⟩
    · exact ⟨right_mem_segment ℝ _ _,fun h ↦ h (Or.inr hq)⟩


private theorem connectedComponentIn_union_eq_of_closed_disjoint {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAc : IsConnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  have hsub := connectedComponentIn_subset (A ∪ B) x
  have hCover := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_connectedComponentIn (F := A ∪ B) (x := x)) A B hA hB hsub (by
      rw [disjoint_iff_inter_eq_empty.mp hAB, inter_empty])
  refine subset_antisymm (hCover.resolve_right fun h ↦
    disjoint_left.mp hAB hx (h (mem_connectedComponentIn (Or.inl hx)))) ?_
  exact hAc.isPreconnected.subset_connectedComponentIn hx subset_union_left

omit [ProperSpace E] in
/-- A crosscut joining distinct components of a finite closed complement
merges precisely those two components. Every other component stays the
same. This conclusion concerns the closed complement of the cut domain. -/
public theorem connectedComponents_merge_along_segment {ι : Type*} [Finite ι]
    (K : ι → Set E) (hK : ∀ k, IsClosed (K k)) (hConn : ∀ k, IsConnected (K k))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j))
    {i j : ι} (hij : i ≠ j) {p q : E} (hp : p ∈ K i) (hq : q ∈ K j)
    (hInside : openSegment ℝ p q ⊆ (⋃ k, K k)ᶜ) :
    let S := ((⋃ k, K k)ᶜ \ segment ℝ p q)ᶜ
    p ≠ q ∧ connectedComponentIn S p = K i ∪ K j ∪ segment ℝ p q ∧
      (∀ k, k ≠ i → k ≠ j → ∀ z ∈ K k, connectedComponentIn S z = K k) := by
  classical
  intro S
  let P := segment ℝ p q
  let M := K i ∪ K j ∪ P
  let G := ⋃ k : {k : ι // k ≠ i ∧ k ≠ j}, K k.val
  have hS : S = M ∪ G := by
    ext z
    change z ∈ (((⋃ k, K k)ᶜ \ P)ᶜ) ↔ z ∈ M ∪ G
    rw [Set.compl_sdiff, compl_compl, union_comm P (⋃ k, K k)]
    constructor
    · rintro (hz | hz)
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
        by_cases hki : k = i
        · exact Or.inl (Or.inl (Or.inl (hki ▸ hk)))
        by_cases hkj : k = j
        · exact Or.inl (Or.inl (Or.inr (hkj ▸ hk)))
        · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hki,hkj⟩,hk⟩)
      · exact Or.inl (Or.inr hz)
    · rintro (((hz | hz) | hz) | hz)
      · exact Or.inl (mem_iUnion.mpr ⟨i,hz⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨j,hz⟩)
      · exact Or.inr hz
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
        exact Or.inl (mem_iUnion.mpr ⟨k.val,hk⟩)
  have hPG (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : Disjoint P (K k) := by
    apply disjoint_left.mpr
    intro z hz hzK
    have hzp : z ≠ p := fun h ↦ disjoint_left.mp (hDis hki) (h ▸ hzK) hp
    have hzq : z ≠ q := fun h ↦ disjoint_left.mp (hDis hkj) (h ▸ hzK) hq
    exact hInside (mem_openSegment_of_ne_left_right hzp.symm hzq.symm hz) (mem_iUnion.mpr ⟨k,hzK⟩)
  have hPC : IsCompact P := by
    rw [show P = _ from segment_eq_image_lineMap ℝ p q]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hM : IsClosed M := ((hK i).union (hK j)).union hPC.isClosed
  have hG : IsClosed G := isClosed_iUnion_of_finite (fun k ↦ hK k.val)
  have hMG : Disjoint M G := by
    apply disjoint_left.mpr
    intro z hz hzG
    obtain ⟨k,hk⟩ := mem_iUnion.mp hzG
    rcases hz with (hi | hj) | hp'
    · exact disjoint_left.mp (hDis k.property.1) hk hi
    · exact disjoint_left.mp (hDis k.property.2) hk hj
    · exact disjoint_left.mp (hPG k.val k.property.1 k.property.2) hp' hk
  have hMconn : IsConnected M := by
    have hP : IsConnected P := by
      rw [show P = _ from segment_eq_image_lineMap ℝ p q]
      exact (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image _ AffineMap.lineMap_continuous.continuousOn
    have hPj : IsConnected (P ∪ K j) := hP.union ⟨q,right_mem_segment ℝ _ _,hq⟩ (hConn j)
    have hAll : IsConnected (K i ∪ (P ∪ K j)) := (hConn i).union
      ⟨p,hp,Or.inl (left_mem_segment ℝ _ _)⟩ hPj
    simpa only [M, union_assoc, union_comm P (K j)] using hAll
  refine ⟨fun h ↦ disjoint_left.mp (hDis hij) (h ▸ hp) hq,?_,?_⟩
  · rw [hS]
    exact connectedComponentIn_union_eq_of_closed_disjoint hM hG hMG hMconn (Or.inl (Or.inl hp))
  · intro k hki hkj z hz
    let Z := ⋃ l : {l : ι // l ≠ k}, K l.val
    have hZ : IsClosed Z := isClosed_iUnion_of_finite (fun l ↦ hK l.val)
    have hSZ : S = K k ∪ (Z ∪ P) := by
      ext y
      change y ∈ (((⋃ l, K l)ᶜ \ P)ᶜ) ↔ y ∈ K k ∪ (Z ∪ P)
      rw [Set.compl_sdiff, compl_compl, union_comm P (⋃ k, K k)]
      constructor
      · rintro (hy | hy)
        · obtain ⟨l,hl⟩ := mem_iUnion.mp hy
          by_cases h : l = k
          · exact Or.inl (h ▸ hl)
          · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨l,h⟩,hl⟩))
        · exact Or.inr (Or.inr hy)
      · rintro (hy | hy | hy)
        · exact Or.inl (mem_iUnion.mpr ⟨k,hy⟩)
        · obtain ⟨l,hl⟩ := mem_iUnion.mp hy
          exact Or.inl (mem_iUnion.mpr ⟨l.val,hl⟩)
        · exact Or.inr hy
    have hkd : Disjoint (K k) (Z ∪ P) := by
      apply disjoint_left.mpr
      intro y hy hy'
      rcases hy' with hyZ | hyP
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hyZ
        exact disjoint_left.mp (hDis l.property) hl hy
      · exact disjoint_left.mp (hPG k hki hkj) hyP hy
    rw [hSZ]
    exact connectedComponentIn_union_eq_of_closed_disjoint (hK k)
      (hZ.union hPC.isClosed) hkd (hConn k) hz


/-- A bounded component of a finite closed complement can be joined to
another component by a proper straight crosscut. In the new closed
complement, exactly the two endpoint components have merged. -/
public theorem exists_proper_segment_merging_a_compact_complement_component
    {ι : Type*} [Finite ι] (K : ι → Set E)
    (hK : ∀ k, IsClosed (K k)) (hConn : ∀ k, IsConnected (K k))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (i : ι) (hCompact : IsCompact (K i)) (hOther : ∃ j, i ≠ j) :
    let U := (⋃ k, K k)ᶜ
    ∃ j, i ≠ j ∧ ∃ p ∈ K i ∩ frontier U, ∃ q ∈ K j ∩ frontier U, p ≠ q ∧
      openSegment ℝ p q ⊆ U ∧ segment ℝ p q ∩ Uᶜ = {p,q} ∧
      IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) ∧
      IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) ∧
      connectedComponentIn (U \ segment ℝ p q)ᶜ p = K i ∪ K j ∪ segment ℝ p q ∧
      (∀ k, k ≠ i → k ≠ j → ∀ z ∈ K k,
        connectedComponentIn (U \ segment ℝ p q)ᶜ z = K k) := by
  classical
  intro U
  let B := ⋃ k : {k : ι // k ≠ i}, K k.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun k ↦ hK k.val
  have hBi : Disjoint (K i) B := by
    apply disjoint_left.mpr
    intro z hz hzB
    obtain ⟨k,hk⟩ := mem_iUnion.mp hzB
    exact disjoint_left.mp (hDis k.property) hk hz
  obtain ⟨l,hl⟩ := hOther
  obtain ⟨z,hz⟩ := (hConn l).nonempty
  have hBn : B.Nonempty := ⟨z,mem_iUnion.mpr ⟨⟨l,hl.symm⟩,hz⟩⟩
  have hCover : K i ∪ B = ⋃ k, K k := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨i,hz⟩
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨k.val,hk⟩
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      by_cases h : k = i
      · exact Or.inl (h ▸ hk)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
  have hC := exists_proper_segment_crosscut_of_closed_complement_parts hCompact hB
    (hConn i).nonempty hBn hBi
  dsimp only at hC
  rw [hCover] at hC
  obtain ⟨p,⟨hp,hpf⟩,q,⟨hq,hqf⟩,hpq,hInside,hEnds,hEmbed,hProper⟩ := hC
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  obtain ⟨_,hMerged,hSame⟩ :=
    connectedComponents_merge_along_segment K hK hConn hDis j.property.symm hp hj hInside
  exact ⟨j.val,j.property.symm,p,⟨hp,hpf⟩,q,⟨hj,hqf⟩,hpq,hInside,hEnds,hEmbed,hProper,hMerged,hSame⟩

end LeanGeometry.Ilmanen1995
