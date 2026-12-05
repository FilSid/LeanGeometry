module

public import LeanGeometry.Ilmanen1995.RefinedBoundaryCycles
public import LeanGeometry.Ilmanen1995.SlitBoundaryCycleSplice
import Mathlib.Algebra.Group.End

/-! # The actual successor with both slit shores subdivided -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function

variable {D S : Type*}

/-- Every retained label is a singleton and each new shore has its own length. -/
public abbrev slitSpliceLength (l : Bool → ℕ) : D ⊕ Bool → ℕ
  | .inl _ => 1
  | .inr s => l s

/-- All fibers of the refinement are positive. -/
public theorem slitSpliceLength_pos (l : Bool → ℕ) (hl : ∀ s, 0 < l s) :
    ∀ u : D ⊕ Bool, 0 < slitSpliceLength l u := by
  rintro (d | s)
  · exact Nat.zero_lt_succ 0
  · exact hl s

/-- Flatten the singleton old fibers and retain the index within each new shore. -/
@[expose] public def slitSpliceIndices (l : Bool → ℕ) :
    (Σ u : D ⊕ Bool, Fin (slitSpliceLength l u)) ≃ D ⊕ (Σ s : Bool, Fin (l s)) :=
  (sumSigmaDistrib (fun u ↦ Fin (slitSpliceLength l u))).trans
    (((sigmaEquivProd D (Fin 1)).trans (prodUnique D (Fin 1))).sumCongr (Equiv.refl _))

@[simp] public theorem slitSpliceIndices_inl (l : Bool → ℕ) (d : D) (j : Fin 1) :
    slitSpliceIndices l (⟨Sum.inl d,j⟩ : Σ u : D ⊕ Bool, Fin (slitSpliceLength l u)) =
      Sum.inl d := rfl

@[simp] public theorem slitSpliceIndices_inr (l : Bool → ℕ) (s : Bool) (j : Fin (l s)) :
    slitSpliceIndices l (⟨Sum.inr s,j⟩ : Σ u : D ⊕ Bool, Fin (slitSpliceLength l u)) =
      Sum.inr ⟨s,j⟩ := rfl

@[simp] public theorem slitSpliceIndices_symm_inl (l : Bool → ℕ) (d : D) :
    (slitSpliceIndices l).symm (Sum.inl d) = ⟨Sum.inl d,(0 : Fin 1)⟩ := rfl

@[simp] public theorem slitSpliceIndices_symm_inr (l : Bool → ℕ) (s : Bool) (j : Fin (l s)) :
    (slitSpliceIndices (D := D) l).symm (Sum.inr ⟨s,j⟩) = ⟨Sum.inr s,j⟩ := rfl

/-- Contract the two directed refinement chains to their shore labels
while retaining every old label. -/
@[expose] public def slitBoundarySpliceContract (l : Bool → ℕ) :
    D ⊕ (Σ s : Bool, Fin (l s)) → D ⊕ Bool :=
  Sum.elim Sum.inl (Sum.inr ∘ Sigma.fst)

/-- The old retained intervals have length one and the two new directed
intervals have separately prescribed positive refinement lengths. -/
public noncomputable def slitBoundaryRefinedSplice
    (p : Perm D) (a b : D) (l : Bool → ℕ) (hl : ∀ s, 0 < l s) :
    Perm (D ⊕ (Σ s : Bool, Fin (l s))) :=
  (slitSpliceIndices l).permCongr
    (refinedChordSuccessor (slitBoundaryCycleSplice p a b) (slitSpliceLength l) (slitSpliceLength_pos l hl))

open scoped Classical in
/-- An old predecessor enters the first interval of the newly inserted
shore, while every old join away from the two cut visits is unchanged. -/
public theorem slitBoundaryRefinedSplice_old
    (p : Perm D) {a b : D} (hab : a ≠ b) (l : Bool → ℕ) (hl : ∀ s, 0 < l s) (d : D) :
    slitBoundaryRefinedSplice p a b l hl (Sum.inl d) =
      if p d = a then Sum.inr ⟨false, ⟨0,hl false⟩⟩
      else if p d = b then Sum.inr ⟨true, ⟨0,hl true⟩⟩ else Sum.inl (p d) := by
  classical
  have hIndex : (slitSpliceIndices l).symm (Sum.inl d) = ⟨Sum.inl d, (0 : Fin 1)⟩ := rfl
  rw [slitBoundaryRefinedSplice, Equiv.permCongr_apply, hIndex, refinedChordSuccessor_apply]
  have hLast : ¬((0 : Fin 1).val + 1 < slitSpliceLength l (Sum.inl d)) := by change ¬(1 < 1); decide
  rw [dite_eq_right hLast]
  let first (x : D ⊕ Bool) := (slitSpliceIndices l) ⟨x,⟨0,slitSpliceLength_pos l hl x⟩⟩
  change first (slitBoundaryCycleSplice p a b (Sum.inl d)) = _
  rw [slitBoundaryCycleSplice_old p hab]
  split_ifs <;> rfl

/-- Before the final interval a new shore advances one rank. Its final
interval joins the prescribed old outgoing occurrence at the opposite
physical endpoint of that shore. -/
public theorem slitBoundaryRefinedSplice_shore
    (p : Perm D) {a b : D} (hab : a ≠ b) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (s : Bool) (i : Fin (l s)) :
    slitBoundaryRefinedSplice p a b l hl (Sum.inr ⟨s,i⟩) =
      if h : i.val+1 < l s then Sum.inr ⟨s,⟨i.val+1,h⟩⟩
      else Sum.inl (if s then a else b) := by
  have hIndex : (slitSpliceIndices (D := D) l).symm (Sum.inr ⟨s,i⟩) = ⟨Sum.inr s,i⟩ := rfl
  rw [slitBoundaryRefinedSplice, Equiv.permCongr_apply, hIndex, refinedChordSuccessor_apply]
  by_cases h : i.val + 1 < l s
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    cases s
    · rw [slitBoundaryCycleSplice_false]
      rfl
    · rw [slitBoundaryCycleSplice_true p hab]
      rfl

/-- The initial interval label in a retained singleton or a new shore chain. -/
@[expose] public def slitBoundaryRefinedSpliceFirst (l : Bool → ℕ) (hl : ∀ s, 0 < l s) :
    D ⊕ Bool → D ⊕ (Σ s : Bool, Fin (l s))
  | .inl d => .inl d
  | .inr s => .inr ⟨s,⟨0,hl s⟩⟩

/-- The terminal interval label in a retained singleton or a new shore chain. -/
@[expose] public def slitBoundaryRefinedSpliceLast (l : Bool → ℕ) (hl : ∀ s, 0 < l s) :
    D ⊕ Bool → D ⊕ (Σ s : Bool, Fin (l s))
  | .inl d => .inl d
  | .inr s => .inr ⟨s,⟨l s - 1, by have := hl s; omega⟩⟩

/-- The last interval maps to the first interval of the coarse successor.
This includes both joins of each new shore and all unchanged old joins. -/
public theorem slitBoundaryRefinedSplice_last_to_first
    (p : Perm D) {a b : D} (hab : a ≠ b) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (u : D ⊕ Bool) :
    slitBoundaryRefinedSplice p a b l hl (slitBoundaryRefinedSpliceLast l hl u) =
      slitBoundaryRefinedSpliceFirst l hl (slitBoundaryCycleSplice p a b u) := by
  classical
  cases u with
  | inl d =>
    change slitBoundaryRefinedSplice p a b l hl (.inl d) = _
    rw [slitBoundaryRefinedSplice_old p hab, slitBoundaryCycleSplice_old p hab]
    split_ifs <;> rfl
  | inr s =>
    let i : Fin (l s) := ⟨l s-1,by have := hl s; omega⟩
    change slitBoundaryRefinedSplice p a b l hl (.inr ⟨s,i⟩) = _
    have hi : ¬i.val + 1 < l s := by dsimp [i]; have := hl s; omega
    rw [slitBoundaryRefinedSplice_shore p hab, dite_eq_right hi]
    cases s
    · rw [slitBoundaryCycleSplice_false]
      rfl
    · rw [slitBoundaryCycleSplice_true p hab]
      rfl

private theorem permCongr_sameCycle_iff (e : D ≃ S) (p : Perm D) (u v : D) :
    (e.permCongr p).SameCycle (e u) (e v) ↔ p.SameCycle u v := by
  have hEval (k : ℤ) : ((e.permCongr p)^k) (e u) = e ((p^k) u) := by
    change ((e.permCongrHom p)^k) (e u) = _
    rw [← map_zpow]
    change e ((p^k) (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,e.injective ((hEval k).symm.trans h)⟩
  · rintro ⟨k,h⟩
    exact ⟨k,(hEval k).trans (congrArg e h)⟩

/-- Renaming the labels induces the exact equivalence of cyclic walks. -/
public def permCongr_orbitEquiv (e : D ≃ S) (p : Perm D) :
    EdgeSideOrbit p ≃ EdgeSideOrbit (e.permCongr p) :=
  Quotient.congr e (fun u v ↦ (permCongr_sameCycle_iff e p u v).symm)

@[simp] public theorem permCongr_orbitEquiv_apply (e : D ≃ S) (p : Perm D) (u : D) :
    permCongr_orbitEquiv e p (edgeSideOrbitOf p u) = edgeSideOrbitOf (e.permCongr p) (e u) := by
  unfold permCongr_orbitEquiv
  rfl

@[simp] public theorem permCongr_orbitEquiv_symm_apply (e : D ≃ S) (p : Perm D) (v : S) :
    (permCongr_orbitEquiv e p).symm (edgeSideOrbitOf (e.permCongr p) v) =
      edgeSideOrbitOf p (e.symm v) := by
  unfold permCongr_orbitEquiv
  rfl

/-- Two fine labels lie on the same boundary walk precisely when their
coarse labels lie on the same walk after the two-shore splice. -/
public theorem slitBoundaryRefinedSplice_sameCycle_iff
    (p : Perm D) (a b : D) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (u v : D ⊕ (Σ s : Bool, Fin (l s))) :
    (slitBoundaryRefinedSplice p a b l hl).SameCycle u v ↔
      (slitBoundaryCycleSplice p a b).SameCycle (slitBoundarySpliceContract l u)
        (slitBoundarySpliceContract l v) := by
  let E := slitSpliceIndices (D := D) l
  have hProj (x : D ⊕ (Σ s : Bool, Fin (l s))) :
      (E.symm x).1 = slitBoundarySpliceContract l x := by
    cases x <;> rfl
  have h := permCongr_sameCycle_iff E
    (refinedChordSuccessor (slitBoundaryCycleSplice p a b) (slitSpliceLength l) (slitSpliceLength_pos l hl))
    (E.symm u) (E.symm v)
  rw [E.apply_symm_apply, E.apply_symm_apply, refinedChordSuccessor_sameCycle_iff, hProj, hProj] at h
  exact h

/-- Contracting the two positive refinement chains identifies the exact
cycle label sets of the refined and unrefined splices. -/
public noncomputable def slitBoundaryRefinedSplice_orbitEquiv
    (p : Perm D) (a b : D) (l : Bool → ℕ) (hl : ∀ s, 0 < l s) :
    EdgeSideOrbit (slitBoundaryRefinedSplice p a b l hl) ≃
      EdgeSideOrbit (slitBoundaryCycleSplice p a b) :=
  (permCongr_orbitEquiv (slitSpliceIndices l) _).symm.trans
    (refinedChordSuccessor_orbitEquiv _ _ _)

@[simp] public theorem slitBoundaryRefinedSplice_orbitEquiv_apply
    (p : Perm D) (a b : D) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (u : D ⊕ (Σ s : Bool, Fin (l s))) :
    slitBoundaryRefinedSplice_orbitEquiv p a b l hl
      (edgeSideOrbitOf (slitBoundaryRefinedSplice p a b l hl) u) =
      edgeSideOrbitOf (slitBoundaryCycleSplice p a b) (slitBoundarySpliceContract l u) := by
  unfold slitBoundaryRefinedSplice_orbitEquiv
  unfold permCongr_orbitEquiv
  cases u <;> rfl

open scoped Classical in
/-- The exact old-successor and ordered shore readouts characterize the
refined splice after any bijective renaming of the physical occurrences. -/
public theorem slitBoundaryRefinedSplice_permCongr_iff
    (p : Perm D) {a b : D} (hab : a ≠ b) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (e : D ⊕ (Σ s : Bool, Fin (l s)) ≃ S) (next : Perm S) :
    next = e.permCongr (slitBoundaryRefinedSplice p a b l hl) ↔
      (∀ d, next (e (Sum.inl d)) =
        e (if p d = a then Sum.inr ⟨false,⟨0,hl false⟩⟩
          else if p d = b then Sum.inr ⟨true,⟨0,hl true⟩⟩ else Sum.inl (p d))) ∧
      (∀ s (i : Fin (l s)), next (e (Sum.inr ⟨s,i⟩)) =
        e (if h : i.val+1 < l s then Sum.inr ⟨s,⟨i.val+1,h⟩⟩ else Sum.inl (if s then a else b))) := by
  classical
  constructor
  · rintro rfl
    exact ⟨fun d ↦ by simp only [Equiv.permCongr_apply, e.symm_apply_apply,
      slitBoundaryRefinedSplice_old p hab], fun s i ↦ by simp only [Equiv.permCongr_apply,
        e.symm_apply_apply, slitBoundaryRefinedSplice_shore p hab]⟩
  · rintro ⟨hOld,hShore⟩
    apply Equiv.ext
    intro x
    obtain ⟨d | ⟨s,i⟩,rfl⟩ := e.surjective x
    · simpa only [Equiv.permCongr_apply, e.symm_apply_apply, slitBoundaryRefinedSplice_old p hab]
        using hOld d
    · simpa only [Equiv.permCongr_apply, e.symm_apply_apply, slitBoundaryRefinedSplice_shore p hab]
        using hShore s i

/-- An actual successor with the indicated fine traversal has precisely the
coarse splice cycles. The equivalence reads every actual representative
by contracting its fine label. -/
public theorem exists_slitBoundaryRefinedSplice_orbitEquiv_of_successor
    (p : Perm D) (a b : D) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (e : D ⊕ (Σ s : Bool, Fin (l s)) ≃ S) (next : Perm S)
    (hNext : next = e.permCongr (slitBoundaryRefinedSplice p a b l hl)) :
    ∃ Q : EdgeSideOrbit next ≃ EdgeSideOrbit (slitBoundaryCycleSplice p a b),
      ∀ z, Q (edgeSideOrbitOf next (e z)) =
        edgeSideOrbitOf (slitBoundaryCycleSplice p a b) (slitBoundarySpliceContract l z) := by
  subst next
  refine ⟨(permCongr_orbitEquiv e _).symm.trans (slitBoundaryRefinedSplice_orbitEquiv p a b l hl), ?_⟩
  intro z
  simp only [Equiv.trans_apply, permCongr_orbitEquiv_symm_apply,
    e.symm_apply_apply, slitBoundaryRefinedSplice_orbitEquiv_apply]

/-- Inserting a positively subdivided slit between distinct old cycles
reduces the old number of cyclic boundary walks by exactly one. -/
public theorem slitBoundaryRefinedSplice_card_orbits_add_one [Finite D]
    (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b) (l : Bool → ℕ) (hl : ∀ s, 0 < l s) :
    Nat.card (EdgeSideOrbit (slitBoundaryRefinedSplice p a b l hl)) + 1 = Nat.card (EdgeSideOrbit p) := by
  rw [Nat.card_congr (slitBoundaryRefinedSplice_orbitEquiv p a b l hl)]
  exact slitBoundaryCycleSplice_card_orbits_add_one p hab

end LeanGeometry.Ilmanen1995
