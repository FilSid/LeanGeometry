module

public import LeanGeometry.Ilmanen1995.PolygonChordRefinement
import all LeanGeometry.Ilmanen1995.PolygonAnnulusTopEdgeFan
import Mathlib.Tactic.Linarith

/-! # A finer chord subdivision respects each old native mesh edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set

local notation "I" => Icc (0 : ℝ) 1

/-- The open interval between two consecutive subdivision nodes contains
no other node of the same ordered subdivision. -/
public theorem orderedNodes_disjoint_openChild {n : ℕ} {p : Fin (n+1) → ℝ}
    (hp : StrictMono p) (j : Fin n) :
    Disjoint (range p) (Ioo (p j.castSucc) (p j.succ)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨i,rfl⟩ ⟨hl,hr⟩
  have hl' := hp.lt_iff_lt.mp hl
  have hr' := hp.lt_iff_lt.mp hr
  change j.val < i.val at hl'
  change i.val < j.val+1 at hr'
  omega

/-- When the finer ordered list includes all the old nodes, each fine
child is contained in one and only one old child. In particular a fine
child never crosses an old vertex. -/
public theorem orderedChordChild_existsUnique_parent
    {n m : ℕ} (hn : 0 < n) {p : Fin (n+1) → ℝ} {q : Fin (m+1) → ℝ}
    (hp : StrictMono p) (hq : StrictMono q)
    (h₀ : p 0 = 0) (h₁ : p (Fin.last n) = 1) (hQ : range q ⊆ I)
    (hNested : range p ⊆ range q) (j : Fin m) :
    ∃! i : Fin n, Icc (q j.castSucc) (q j.succ) ⊆ Icc (p i.castSucc) (p i.succ) := by
  let a := q j.castSucc
  let b := q j.succ
  let mid : ℝ := (a+b)/2
  have hab : a < b := hq Fin.castSucc_lt_succ
  have hm : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩
  have hAI : a ∈ I := hQ (mem_range_self j.castSucc)
  have hBI : b ∈ I := hQ (mem_range_self j.succ)
  have hMI : mid ∈ Icc (p 0) (p (Fin.last n)) := by
    rw [h₀,h₁]
    exact ⟨hAI.1.trans hm.1.le,hm.2.le.trans hBI.2⟩
  obtain ⟨i,hi⟩ := cover_cells hn hp hMI
  have hAvoid {t : ℝ} (ht : t ∈ range p) : t ∉ Ioo a b :=
    disjoint_left.mp (orderedNodes_disjoint_openChild hq j) (hNested ht)
  have hiL : p i.castSucc ≤ a := le_of_not_gt fun h ↦ hAvoid (mem_range_self i.castSucc)
    ⟨h,hi.1.trans_lt hm.2⟩
  have hiR : b ≤ p i.succ := le_of_not_gt fun h ↦ hAvoid (mem_range_self i.succ)
    ⟨hm.1.trans_le hi.2,h⟩
  refine ⟨i,Icc_subset_Icc hiL hiR,?_⟩
  intro k hk
  have hkin := hk (Ioo_subset_Icc_self hm)
  rcases lt_trichotomy k i with hki | he | hik
  · have h := hp.monotone (show k.succ ≤ i.castSucc from Nat.succ_le_of_lt hki)
    exact (hm.1.not_ge (hkin.2.trans (h.trans hiL))).elim
  · exact he
  · have h := hp.monotone (show i.succ ≤ k.castSucc from Nat.succ_le_of_lt hik)
    exact (hm.2.not_ge (hiR.trans (h.trans hkin.1))).elim

/-- On a genuine chord covered by actual native edge faces, any finer
ordered list including the native vertices puts a given fine child
within exactly one old indexed mesh edge. The closed fine segment is
included in the physical convex hull of that edge. -/
public theorem exists_nativeChordChild_parent
    (K : SimplicialComplex ℝ Schoenflies.Plane) (hFinite : K.faces.Finite)
    {a b : Schoenflies.Plane} (hne : a ≠ b)
    (hCover : segment ℝ a b ⊆
      ⋃ s : {s : Finset Schoenflies.Plane // s ∈ K.faces ∧ s.card ≤ 2 ∧
        (s : Set Schoenflies.Plane) ⊆ segment ℝ a b}, convexHull ℝ (s.val : Set Schoenflies.Plane))
    {m : ℕ} (q : Fin (m+1) → ℝ) (hq : StrictMono q) (hQ : range q ⊆ I)
    (hMarks : {t ∈ I | lineMap a b t ∈ K.vertices} ⊆ range q) :
    ∃ (n : ℕ) (p : Fin (n+1) → ℝ), 0 < n ∧ StrictMono p ∧
      p 0 = 0 ∧ p (Fin.last n) = 1 ∧ range p = {t ∈ I | lineMap a b t ∈ K.vertices} ∧
      (∀ i : Fin n, ({lineMap a b (p i.castSucc),lineMap a b (p i.succ)} : Finset Schoenflies.Plane) ∈ K.faces) ∧
      ∀ j : Fin m, ∃! i : Fin n,
        Icc (q j.castSucc) (q j.succ) ⊆ Icc (p i.castSucc) (p i.succ) ∧
        segment ℝ (lineMap a b (q j.castSucc)) (lineMap a b (q j.succ)) ⊆
          convexHull ℝ ({lineMap a b (p i.castSucc),lineMap a b (p i.succ)} : Set Schoenflies.Plane) := by
  obtain ⟨n,p,hn,hp,h₀,h₁,hRange,hEdge,_⟩ := exists_ordered_chord_edge_subdivision K hFinite hne hCover
  refine ⟨n,p,hn,hp,h₀,h₁,hRange,hEdge,fun j ↦ ?_⟩
  obtain ⟨i,hi,hUnique⟩ :=
    orderedChordChild_existsUnique_parent hn hp hq h₀ h₁ hQ (hRange.symm ▸ hMarks) j
  refine ⟨i,⟨hi,?_⟩,fun k hk ↦ hUnique k hk.1⟩
  rw [convexHull_pair,← image_segment ℝ (lineMap a b) (p i.castSucc) (p i.succ),
    ← image_segment ℝ (lineMap a b) (q j.castSucc) (q j.succ),
    segment_eq_Icc (hp.monotone (Fin.castSucc_le_succ i)),
    segment_eq_Icc (hq.monotone (Fin.castSucc_le_succ j))]
  exact image_mono hi

end LeanGeometry.Ilmanen1995
