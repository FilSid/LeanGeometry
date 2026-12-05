module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Embedded edges of finitely intersecting periodic material curves

Mark every mutual intersection on each curve, sort its finitely many
parameter preimages, and include both copies of the period seam. A
further midpoint cut prevents a whole closed period from being treated as
one embedded edge. Distinct edges can meet only at their common endpoints.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set

/-- A finite set of times in a compact period interval can be put into an
ordered subdivision with at least two edges. The only additional times
are the ends of the period and its midpoint. -/
public theorem exists_period_subdivision_nodes_of_finite_set {a b : ℝ} (hab : a < b)
    {P : Set ℝ} (hP : P.Finite) (hsub : P ⊆ Icc a b) :
    ∃ (n : ℕ) (p : Fin (n + 1) → ℝ), 2 ≤ n ∧ StrictMono p ∧
      p 0 = a ∧ p (Fin.last n) = b ∧
      range p = insert a (insert b (insert ((a+b)/2) P)) := by
  classical
  let c : ℝ := (a+b)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let A : Finset ℝ := insert a (insert b (insert c hP.toFinset))
  have hcard : 3 ≤ A.card := by
    have hle : ({a,b,c} : Finset ℝ) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, A] at hx ⊢
      tauto
    have hbc' : b ∉ ({c} : Finset ℝ) := by simpa only [Finset.mem_singleton] using hcb.ne'
    have habc' : a ∉ ({b,c} : Finset ℝ) := by simp [hab.ne,hac.ne]
    have h := Finset.card_le_card hle
    rwa [Finset.card_insert_of_notMem habc', Finset.card_insert_of_notMem hbc',
      Finset.card_singleton] at h
  let n := A.card - 1
  have hn : 2 ≤ n := by dsimp only [n]; omega
  have hAn : A.card = n + 1 := by dsimp only [n]; omega
  let p := A.orderEmbOfFin hAn
  have hp : StrictMono p := (A.orderEmbOfFin hAn).strictMono
  have hrange : range p = insert a (insert b (insert c P)) := by
    rw [show range p = (A : Set ℝ) from A.range_orderEmbOfFin hAn]
    simp only [A, Finset.coe_insert, hP.coe_toFinset]
  have hRangeSub : range p ⊆ Icc a b := by
    rw [hrange]
    refine insert_subset_iff.mpr ⟨left_mem_Icc.mpr hab.le,
      insert_subset_iff.mpr ⟨right_mem_Icc.mpr hab.le,
      insert_subset_iff.mpr ⟨⟨hac.le,hcb.le⟩, hsub⟩⟩⟩
  obtain ⟨i, hi⟩ : a ∈ range p := by rw [hrange]; exact mem_insert _ _
  obtain ⟨j, hj⟩ : b ∈ range p := by rw [hrange]; exact mem_insert_of_mem _ (mem_insert _ _)
  have hstart : p 0 = a := le_antisymm
    ((hp.monotone (Fin.zero_le i)).trans hi.le) (hRangeSub (mem_range_self 0)).1
  have hstop : p (Fin.last n) = b := le_antisymm (hRangeSub (mem_range_self _)).2
    (hj.ge.trans (hp.monotone (Fin.le_last j)))
  exact ⟨n, p, hn, hp, hstart, hstop, hrange⟩

private theorem exists_index_mem_Ioc_of_mem_end_Ioc {n : ℕ} (p : Fin (n+1) → ℝ) {t : ℝ}
    (ht : t ∈ Ioc (p 0) (p (Fin.last n))) :
    ∃ j : Fin n, t ∈ Ioc (p j.castSucc) (p j.succ) := by
  let f (k : ℕ) := if h : k < n + 1 then p ⟨k, h⟩ else p 0
  have h0 : f 0 = p 0 := by
    simp only [f, dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hn : f n = p (Fin.last n) := by
    simp only [f, dite_eq_left (Nat.lt_succ_self n)]
    rfl
  have ht' : t ∈ Ioc (f 0) (f n) := by rwa [h0,hn]
  obtain ⟨j, hj⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n f ht')
  obtain ⟨hjlt, hjI⟩ := mem_iUnion.mp hj
  have hjlt' := Finset.mem_range.mp hjlt
  let k : Fin n := ⟨j,hjlt'⟩
  have hjL : f j = p k.castSucc := by
    simp only [f, dite_eq_left (Nat.lt_succ_of_lt hjlt')]
    rfl
  have hjR : f (j+1) = p k.succ := by
    simp only [f, dite_eq_left (Nat.succ_lt_succ hjlt')]
    rfl
  exact ⟨k, by rwa [←hjL,←hjR]⟩

private theorem node_notMem_open_cell {n : ℕ} {p : Fin (n+1) → ℝ} (hp : StrictMono p)
    (k : Fin (n+1)) (j : Fin n) : p k ∉ Ioo (p j.castSucc) (p j.succ) := by
  intro h
  by_cases hle : k ≤ j.castSucc
  · exact (not_lt_of_ge (hp.monotone hle)) h.1
  · have hle' : j.succ ≤ k := by
      change (j : ℕ) + 1 ≤ k
      have hh : ¬ (k : ℕ) ≤ (j : ℕ) := hle
      omega
    exact (not_lt_of_ge (hp.monotone hle')) h.2

private theorem disjoint_open_cells {n : ℕ} {p : Fin (n+1) → ℝ} (hp : StrictMono p)
    {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Ioo (p i.castSucc) (p i.succ)) (Ioo (p j.castSucc) (p j.succ)) := by
  rw [disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hh : i.succ ≤ j.castSucc := by
      change (i : ℕ) + 1 ≤ j
      exact hij
    exact (not_lt_of_ge (hi.2.le.trans (hp.monotone hh))) hj.1
  · have hh : j.succ ≤ i.castSucc := by
      change (j : ℕ) + 1 ≤ i
      exact hji
    exact (not_lt_of_ge (hj.2.le.trans (hp.monotone hh))) hi.1

private theorem eq_or_seam_of_period_eq {X : Type*} (γ : ℝ → X) {a b : ℝ}
    (hab : a < b) (hInj : InjOn γ (Ioc a b)) (hClosed : γ b = γ a)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : γ s = γ t) :
    s = t ∨ (s = a ∧ t = b) ∨ (s = b ∧ t = a) := by
  by_cases hs0 : s = a <;> by_cases ht0 : t = a
  · exact Or.inl (hs0.trans ht0.symm)
  · exact Or.inr (Or.inl ⟨hs0, (hInj ⟨hab, le_rfl⟩ ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
      (hClosed.trans (hs0 ▸ h))).symm⟩)
  · exact Or.inr (Or.inr ⟨hInj ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩ ⟨hab, le_rfl⟩
      ((ht0 ▸ h).trans hClosed.symm), ht0⟩)
  · exact Or.inl (hInj ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ h)

private theorem period_image_closed_eq_halfOpen {X : Type*} (γ : ℝ → X) {a b : ℝ}
    (hab : a < b) (hClosed : γ b = γ a) : γ '' Icc a b = γ '' Ioc a b := by
  refine subset_antisymm ?_ (image_mono Ioc_subset_Icc_self)
  rintro _ ⟨t, ht, rfl⟩
  by_cases ht0 : t = a
  · exact ⟨b, ⟨hab, le_rfl⟩, ht0.symm ▸ hClosed⟩
  · exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, rfl⟩

private theorem periodic_equal_next_start {X : Type*} (γ : ℝ → X) {n : ℕ}
    (p : Fin (n+1) → ℝ) (hc : γ (p (Fin.last n)) = γ (p 0)) (i : Fin n) :
    γ (p i.succ) = γ (p (finRotate n i).castSucc) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j, hj⟩ := i
    by_cases h : j < n
    · rw [finRotate_of_lt h]
      rfl
    · have heq : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_gt h)
      subst j
      rw [finRotate_last']
      exact hc

/-- Finitely many once-around continuous material periods with finite mutual
intersections admit actual closed embedded edges. One can prescribe a
finite set of extra split points. Each pair of distinct edges intersects
exactly in its common endpoints, and the last edge meets the first at
the material seam. -/
public theorem exists_finite_periodic_edge_subdivision {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [T2Space X] (γ : ι → ℝ → X) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hγ : ∀ i, Continuous (γ i))
    (hInj : ∀ i, InjOn (γ i) (Ioc (a i) (b i)))
    (hClosed : ∀ i, γ i (b i) = γ i (a i))
    (hFinite : ∀ i j, i ≠ j →
      (γ i '' Ioc (a i) (b i) ∩ γ j '' Ioc (a j) (b j)).Finite)
    {P : Set X} (hP : P.Finite) :
    ∃ (n : ι → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ),
      (∀ i, 2 ≤ n i ∧ StrictMono (p i) ∧ p i 0 = a i ∧ p i (Fin.last (n i)) = b i) ∧
      let L (e : Σ i, Fin (n i)) := p e.1 e.2.castSucc
      let R (e : Σ i, Fin (n i)) := p e.1 e.2.succ
      let edge (e : Σ i, Fin (n i)) := γ e.1 '' Icc (L e) (R e)
      let edgeInterior (e : Σ i, Fin (n i)) := γ e.1 '' Ioo (L e) (R e)
      let endpoints (e : Σ i, Fin (n i)) : Set X := {γ e.1 (L e), γ e.1 (R e)}
      (∀ i, γ i '' Ioc (a i) (b i) = ⋃ j : Fin (n i), edge ⟨i,j⟩) ∧
      (∀ i, P ∩ (γ i '' Ioc (a i) (b i)) ⊆ range (γ i ∘ p i)) ∧
      (∀ e, Topology.IsClosedEmbedding (fun t : Icc (L e) (R e) ↦ γ e.1 t.val)) ∧
      (∀ e, edge e = edgeInterior e ∪ endpoints e) ∧
      (∀ e f, Disjoint (edgeInterior e) (endpoints f)) ∧
      (∀ e f, e ≠ f → edge e ∩ edge f = endpoints e ∩ endpoints f) ∧
      ∀ i (j : Fin (n i)), γ i (R ⟨i,j⟩) = γ i (L ⟨i,finRotate (n i) j⟩) := by
  classical
  let C (i : ι) := γ i '' Ioc (a i) (b i)
  let marks (i : ι) := P ∪ ⋃ j : {j : ι // j ≠ i}, C i ∩ C j.val
  have hmarks (i : ι) : (marks i).Finite :=
    hP.union (finite_iUnion fun j ↦ hFinite i j.val (Ne.symm j.property))
  let times (i : ι) := Ioc (a i) (b i) ∩ γ i ⁻¹' marks i
  have htimes (i : ι) : (times i).Finite :=
    (hmarks i).of_injOn (f := γ i) (fun _ ht ↦ ht.2) ((hInj i).mono inter_subset_left)
  choose n p hn hp hstart hstop hrange using fun i ↦
    exists_period_subdivision_nodes_of_finite_set (hab i) (htimes i)
      ((@inter_subset_left ℝ (Ioc (a i) (b i)) _).trans Ioc_subset_Icc_self)
  refine ⟨n,p,fun i ↦ ⟨hn i,hp i,hstart i,hstop i⟩,?_⟩
  intro L R edge edgeInterior endpoints
  have hIcc (i : ι) (j : Fin (n i)) : Icc (L ⟨i,j⟩) (R ⟨i,j⟩) ⊆ Icc (a i) (b i) :=
    Icc_subset_Icc (hstart i ▸ (hp i).monotone (Fin.zero_le _))
      (hstop i ▸ (hp i).monotone (Fin.le_last _))
  have hIoo (i : ι) (j : Fin (n i)) : Ioo (L ⟨i,j⟩) (R ⟨i,j⟩) ⊆ Ioo (a i) (b i) :=
    Ioo_subset_Ioo (hstart i ▸ (hp i).monotone (Fin.zero_le _))
      (hstop i ▸ (hp i).monotone (Fin.le_last _))
  have hLR (e : Σ i, Fin (n i)) : L e < R e := hp e.1 Fin.castSucc_lt_succ
  have hEdgeC (e : Σ i, Fin (n i)) : edge e ⊆ C e.1 := by
    exact (image_mono (hIcc e.1 e.2)).trans
      (period_image_closed_eq_halfOpen (γ e.1) (hab e.1) (hClosed e.1)).subset
  have hInteriorC (e : Σ i, Fin (n i)) : edgeInterior e ⊆ C e.1 :=
    (image_mono Ioo_subset_Icc_self).trans (hEdgeC e)
  have hMemMark (i : ι) {x : X} (hx : x ∈ C i) (hm : x ∈ marks i) : x ∈ range (γ i ∘ p i) := by
    obtain ⟨t, ht, rfl⟩ := hx
    have hin : t ∈ range (p i) := by
      rw [hrange i]
      exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨ht,hm⟩))
    obtain ⟨k, hk⟩ := hin
    exact ⟨k, congrArg (γ i) hk⟩
  have hAvoidNodes (e : Σ i, Fin (n i)) :
      Disjoint (edgeInterior e) (range (γ e.1 ∘ p e.1)) := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨k, hk⟩
    have htk := eq_or_seam_of_period_eq (γ e.1) (hab e.1) (hInj e.1) (hClosed e.1)
      (Ioo_subset_Icc_self (hIoo e.1 e.2 ht))
      ⟨hstart e.1 ▸ (hp e.1).monotone (Fin.zero_le _),
        hstop e.1 ▸ (hp e.1).monotone (Fin.le_last _)⟩ hk.symm
    rcases htk with h | ⟨h,_⟩ | ⟨h,_⟩
    · exact node_notMem_open_cell (hp e.1) k e.2 (h ▸ ht)
    · exact (hIoo e.1 e.2 ht).1.ne h.symm
    · exact (hIoo e.1 e.2 ht).2.ne h
  have hAvoidOther (e : Σ i, Fin (n i)) (j : ι) (h : e.1 ≠ j) :
      Disjoint (edgeInterior e) (C j) := by
    refine disjoint_left.mpr fun x hx hj ↦ ?_
    have hm : x ∈ marks e.1 :=
      Or.inr (mem_iUnion.mpr ⟨⟨j,Ne.symm h⟩,hInteriorC e hx,hj⟩)
    exact disjoint_left.mp (hAvoidNodes e) hx (hMemMark e.1 (hInteriorC e hx) hm)
  have hEndpoints (e : Σ i, Fin (n i)) : endpoints e ⊆ range (γ e.1 ∘ p e.1) := by
    intro x hx
    rcases (show x = γ e.1 (L e) ∨ x = γ e.1 (R e) from hx) with rfl | rfl
    · exact mem_range_self e.2.castSucc
    · exact mem_range_self e.2.succ
  have hEndpointsEdge (e : Σ i, Fin (n i)) : endpoints e ⊆ edge e := by
    intro x hx
    rcases (show x = γ e.1 (L e) ∨ x = γ e.1 (R e) from hx) with rfl | rfl
    · exact mem_image_of_mem _ ⟨le_rfl,(hLR e).le⟩
    · exact mem_image_of_mem _ ⟨(hLR e).le,le_rfl⟩
  have hInteriorEndpoints (e f : Σ i, Fin (n i)) : Disjoint (edgeInterior e) (endpoints f) := by
    by_cases h : e.1 = f.1
    · obtain ⟨i,j⟩ := e
      obtain ⟨k,l⟩ := f
      change i = k at h
      subst k
      exact (hAvoidNodes ⟨i,j⟩).mono_right (hEndpoints ⟨i,l⟩)
    · exact (hAvoidOther e f.1 h).mono_right ((hEndpointsEdge f).trans (hEdgeC f))
  have hInteriorPair (e f : Σ i, Fin (n i)) (hne : e ≠ f) :
      Disjoint (edgeInterior e) (edgeInterior f) := by
    by_cases h : e.1 = f.1
    · obtain ⟨i,j⟩ := e
      obtain ⟨k,l⟩ := f
      change i = k at h
      subst k
      have hne' : j ≠ l := fun heq ↦ hne (heq ▸ rfl)
      refine disjoint_left.mpr ?_
      rintro x ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
      have ht' := (hIoo i j) ht
      have hs' := (hIoo i l) hs
      have hst := hInj i ⟨hs'.1, hs'.2.le⟩ ⟨ht'.1, ht'.2.le⟩ heq
      exact disjoint_left.mp (disjoint_open_cells (hp i) hne') ht (hst ▸ hs)
    · exact (hAvoidOther e f.1 h).mono_right (hInteriorC f)
  have hClosedParts (e : Σ i, Fin (n i)) : edge e = edgeInterior e ∪ endpoints e := by
    refine subset_antisymm ?_
      (union_subset (image_mono Ioo_subset_Icc_self) (hEndpointsEdge e))
    rintro _ ⟨t, ht, rfl⟩
    by_cases hL : L e = t
    · exact Or.inr (hL ▸ mem_insert _ _)
    by_cases hR : t = R e
    · exact Or.inr (hR.symm ▸ mem_insert_of_mem _ (mem_singleton _))
    exact Or.inl (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 hL, lt_of_le_of_ne ht.2 hR⟩)
  refine ⟨?_,?_,?_,hClosedParts,hInteriorEndpoints,?_,?_⟩
  · intro i
    refine subset_antisymm ?_ (iUnion_subset fun j ↦ hEdgeC ⟨i,j⟩)
    rintro x ⟨t, ht, rfl⟩
    have ht' : t ∈ Ioc (p i 0) (p i (Fin.last (n i))) := by rwa [hstart i,hstop i]
    obtain ⟨j,hj⟩ := exists_index_mem_Ioc_of_mem_end_Ioc (p i) ht'
    exact mem_iUnion.mpr ⟨j, mem_image_of_mem _ (Ioc_subset_Icc_self hj)⟩
  · intro i x hx
    exact hMemMark i hx.2 (Or.inl hx.1)
  · rintro ⟨i,j⟩
    let e : Σ i, Fin (n i) := ⟨i,j⟩
    let : CompactSpace (Icc (L e) (R e)) := isCompact_iff_compactSpace.mp isCompact_Icc
    refine ((hγ i).comp continuous_subtype_val).isClosedEmbedding ?_
    intro t s hts
    have ht := hIcc i j t.property
    have hs := hIcc i j s.property
    have heq := eq_or_seam_of_period_eq (γ i) (hab i) (hInj i) (hClosed i) ht hs hts
    have hseam : ¬ (a i ∈ Icc (L e) (R e) ∧ b i ∈ Icc (L e) (R e)) := by
      intro hh
      have ha : L e = a i :=
        hh.1.1.antisymm (hstart i ▸ (hp i).monotone (Fin.zero_le _))
      have hRb : R e ≤ b i := by
        change p i j.succ ≤ b i
        rw [← hstop i]
        exact (hp i).monotone (Fin.le_last _)
      have hb : R e = b i := hRb.antisymm hh.2.2
      have hja : j.castSucc = 0 := (hp i).injective (ha.trans (hstart i).symm)
      have hjb : j.succ = Fin.last (n i) := (hp i).injective (hb.trans (hstop i).symm)
      have hv0 : (j : ℕ) = 0 := congrArg Fin.val hja
      have hv1 : (j : ℕ) + 1 = n i := congrArg Fin.val hjb
      have hni := hn i
      omega
    rcases heq with h | ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact Subtype.ext h
    · exact False.elim (hseam ⟨ha ▸ t.property, hb ▸ s.property⟩)
    · exact False.elim (hseam ⟨ha ▸ s.property, hb ▸ t.property⟩)
  · intro e f hne
    rw [hClosedParts e,hClosedParts f]
    refine subset_antisymm ?_ (inter_subset_inter (subset_union_right) (subset_union_right))
    rintro x ⟨hx,hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact False.elim (disjoint_left.mp (hInteriorPair e f hne) hx hy)
    · exact False.elim (disjoint_left.mp (hInteriorEndpoints e f) hx hy)
    · exact False.elim (disjoint_left.mp (hInteriorEndpoints f e) hy hx)
    · exact ⟨hx,hy⟩
  · intro i j
    exact periodic_equal_next_start (γ i) (p i) (by rw [hstop i,hstart i,hClosed i]) j

end LeanGeometry.Ilmanen1995
