module

public import LeanGeometry.Ilmanen1995.MaterialRefinedSpliceJoins
public import LeanGeometry.Ilmanen1995.MaterialSpliceEndpointTableOrientation
public import LeanGeometry.Ilmanen1995.MaterialBoundaryReverseCycle

/-! # An actual two-table splice of positively subdivided material shores -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

local notation "I" => unitInterval

variable {D S : Type}

/-- Name the new shores by the first endpoint matching and enumerate the
returning shore in reverse rank order. Old labels are retained. -/
@[expose] public def materialSpliceOrientedFineLabels (l : Bool → ℕ) (left : Bool ≃ Bool) :
    D ⊕ (Σ s : Bool, Fin (l (left s))) ≃ D ⊕ (Σ s : Bool, Fin (l s)) :=
  (Equiv.refl D).sumCongr
    ((Equiv.sigmaCongrRight (fun s ↦ if s then Fin.revPerm else Equiv.refl (Fin (l (left s))))).trans
      (Equiv.sigmaCongrLeft left))

variable {M : Type*} [TopologicalSpace M] {A B : Set M}
  [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace S] [DiscreteTopology S]

open scoped Classical in
/-- The two mixed endpoint tables determine an actual refined splice.
Every retained old join away from the cut visits is compared as a
lifted point. The two closed compressed shores carry the real first and
last endpoint values, and the internal join hypothesis is for the
normalization in which both raw rows run forward.

The result retains the old material corner visits under any required
reversal, gives the refined splice as an actual homeomorphism onto the
finer boundary, and reads its coarse splice cycles on every fine label. -/
public theorem exists_materialRefinedSplice_of_endpoint_tables
    (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b) (oldStart : D → Bool)
    (old : D → I → ↥(MaterialCutOpen.boundary A))
    (H₀ : SlitBoundaryOccurrence p ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH₀ : ∀ d t, H₀ (slitBoundaryPoint p d t) = slitDirectedEdgePath old (d, oldStart d) t)
    (l : Bool → ℕ) (hl : ∀ s, 0 < l s) (e : D ⊕ (Σ s : Bool, Fin (l s)) ≃ S)
    (fine : S → I → ↥(MaterialCutOpen.boundary B))
    (shore : Bool → I → ↥(MaterialCutOpen.boundary B)) (left right : Bool ≃ Bool)
    (hFirst : ∀ s, shore s 0 = fine (e (Sum.inr ⟨s,⟨0,hl s⟩⟩)) 0)
    (hLast : ∀ s (i : Fin (l s)), i.val+1 = l s → shore s 1 = fine (e (Sum.inr ⟨s,i⟩)) 1)
    (hInternal : ∀ s (i j : Fin (l s)), i.val+1 = j.val →
      fine (e (Sum.inr ⟨s,i⟩)) 1 = fine (e (Sum.inr ⟨s,j⟩)) 0)
    (hNeverSplitOther : ∀ d, p d ≠ a → p d ≠ b →
      materialShoreEndpoint old (d, !oldStart d) =
        materialShoreEndpoint old (p d, oldStart (p d)) →
      materialShoreEndpoint fine (e (Sum.inl d), !oldStart d) =
        materialShoreEndpoint fine (e (Sum.inl (p d)), oldStart (p d)))
    (hLeft : ∀ s, shore (left s) 0 = materialShoreEndpoint fine
      (if s then (e (Sum.inl a), oldStart a) else (e (Sum.inl (p.symm a)), !oldStart (p.symm a))))
    (hRight : ∀ s, shore (right s) 1 = materialShoreEndpoint fine
      (if s then (e (Sum.inl b), oldStart b) else (e (Sum.inl (p.symm b)), !oldStart (p.symm b))))
    (other : S → Bool) (alt : Perm S) (H₁ : SlitBoundaryOccurrence alt ≃ₜ ↥(MaterialCutOpen.boundary B))
    (hH₁ : ∀ d t, H₁ (slitBoundaryPoint alt d t) = slitDirectedEdgePath fine (d, other d) t) :
    let rev := decide (right false = left false)
    let q := if rev then slitBoundaryCycleReverse p b else p
    let f := if rev then slitBoundaryCycleReverseStart p b oldStart else oldStart
    let b' := if rev then p.symm b else b
    let lengths := l ∘ left
    let pos (s : Bool) := hl (left s)
    let E := (materialSpliceOrientedFineLabels (D := D) l left).trans e
    let flags : D ⊕ (Σ s : Bool, Fin (lengths s)) → Bool := Sum.elim f Sigma.fst
    let next := E.permCongr (slitBoundaryRefinedSplice q a b' lengths pos)
    ¬q.SameCycle a b' ∧
      ∃ (J₀ : SlitBoundaryOccurrence q ≃ₜ ↥(MaterialCutOpen.boundary A))
        (J₁ : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary B))
        (orbit : EdgeSideOrbit next ≃ EdgeSideOrbit (slitBoundaryCycleSplice q a b')),
        (∀ d t, J₀ (slitBoundaryPoint q d t) = slitDirectedEdgePath old (d, f d) t) ∧
        (∀ d,
          J₀ (slitBoundaryCorner q (if rev ∧ p.SameCycle b d then p.symm d else d)) =
            H₀ (slitBoundaryCorner p d)) ∧
        (∀ u t, J₁ (slitBoundaryPoint next (E u) t) = slitDirectedEdgePath fine (E u, flags u) t) ∧
        (∀ u, orbit (edgeSideOrbitOf next (E u)) =
          edgeSideOrbitOf (slitBoundaryCycleSplice q a b') (slitBoundarySpliceContract lengths u)) := by
  classical
  intro rev q f b' lengths pos E flags next
  let retained (d : D) := fine (e (Sum.inl d))
  have hOldStart (d : D) : slitDirectedEdgePath old (d, oldStart d) 0 =
      materialShoreEndpoint old (d, oldStart d) := by
    cases oldStart d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hOldFinish (d : D) : slitDirectedEdgePath old (d, oldStart d) 1 =
      materialShoreEndpoint old (d, !oldStart d) := by
    cases oldStart d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hOld (d : D) (ha : p d ≠ a) (hb : p d ≠ b) :
      materialShoreEndpoint retained (d, !oldStart d) =
        materialShoreEndpoint retained (p d, oldStart (p d)) := by
    apply hNeverSplitOther d ha hb
    rw [← hOldFinish, ← hOldStart, ← hH₀, ← hH₀, slitBoundaryPoint_end]
    rfl
  have hL (s : Bool) : shore (left s) 0 = materialShoreEndpoint retained
      (if s then (a, oldStart a) else (p.symm a, !oldStart (p.symm a))) := by
    cases s
    · exact hLeft false
    · exact hLeft true
  have hR (s : Bool) : shore (right s) 1 = materialShoreEndpoint retained
      (if s then (b, oldStart b) else (p.symm b, !oldStart (p.symm b))) := by
    cases s
    · exact hRight false
    · exact hRight true
  let coarse := Sum.elim retained (shore ∘ left)
  let cStart := Sum.elim f (fun s : Bool ↦ s)
  obtain ⟨hq,hJoin⟩ :=
    materialShoreEndpoint_cycleSplice_of_endpoint_tables p hab oldStart retained shore left right hOld hL hR
  have hNe : a ≠ b' := (fun h ↦ hq (h ▸ Perm.SameCycle.refl q a))
  have hForFirst (u : D ⊕ Bool) : materialShoreEndpoint coarse (u, cStart u) =
      materialShoreEndpoint fine
        (E (slitBoundaryRefinedSpliceFirst lengths pos u), flags (slitBoundaryRefinedSpliceFirst lengths pos u)) := by
    rcases u with d | s
    · rfl
    cases s
    · exact hFirst (left false)
    · let i : Fin (l (left true)) := ⟨0,hl (left true)⟩
      change shore (left true) 1 = fine (e (Sum.inr ⟨left true,i.rev⟩)) 1
      apply hLast (left true)
      simp only [Fin.val_rev, i]
      have := hl (left true)
      omega
  have hForLast (u : D ⊕ Bool) : materialShoreEndpoint coarse (u, !cStart u) =
      materialShoreEndpoint fine
        (E (slitBoundaryRefinedSpliceLast lengths pos u), !flags (slitBoundaryRefinedSpliceLast lengths pos u)) := by
    rcases u with d | s
    · rfl
    cases s
    · apply hLast (left false)
      change l (left false)-1+1 = l (left false)
      have := hl (left false)
      omega
    · let i : Fin (l (left true)) := ⟨l (left true)-1, by have := hl (left true); omega⟩
      change shore (left true) 0 = fine (e (Sum.inr ⟨left true,i.rev⟩)) 0
      have hi : i.rev = ⟨0,hl (left true)⟩ := Fin.ext (by simp only [Fin.val_rev, i]; have := hl (left true); omega)
      rw [hi]
      exact hFirst (left true)
  have hForInternal (s : Bool) (i : Fin (lengths s)) (hi : i.val+1 < lengths s) :
      materialShoreEndpoint fine (E (Sum.inr ⟨s,i⟩), !flags (Sum.inr ⟨s,i⟩)) =
      materialShoreEndpoint fine
        (E (Sum.inr ⟨s,⟨i.val+1,hi⟩⟩), flags (Sum.inr ⟨s,⟨i.val+1,hi⟩⟩)) := by
    let j : Fin (lengths s) := ⟨i.val+1,hi⟩
    cases s
    · exact hInternal (left false) i j rfl
    · have h : j.rev.val+1 = i.rev.val := by
        simp only [Fin.val_rev, j]
        have := i.isLt
        omega
      exact (hInternal (left true) j.rev i.rev h).symm
  have hFine := materialShoreEndpoint_refinedSplice_joins_of_coarse q hNe lengths pos E coarse
    fine cStart flags hForFirst hForLast hForInternal hJoin
  obtain ⟨J₁,hJ₁⟩ := exists_materialBoundaryOccurrenceHomeomorph_of_chosen_joins E
    (slitBoundaryRefinedSplice q a b' lengths pos) flags fine hFine other alt H₁ hH₁
  obtain ⟨orbit,hOrbit⟩ := exists_slitBoundaryRefinedSplice_orbitEquiv_of_successor q a b'
    lengths pos E next rfl
  let Reoriented (q' : Perm D) (f' : D → Bool) (r : Bool) : Prop :=
    ∃ J : SlitBoundaryOccurrence q' ≃ₜ ↥(MaterialCutOpen.boundary A),
      (∀ d t, J (slitBoundaryPoint q' d t) = slitDirectedEdgePath old (d, f' d) t) ∧
      ∀ d, J (slitBoundaryCorner q' (if r ∧ p.SameCycle b d then p.symm d else d)) =
        H₀ (slitBoundaryCorner p d)
  have hReorient (r : Bool) :
      Reoriented (if r then slitBoundaryCycleReverse p b else p)
        (if r then slitBoundaryCycleReverseStart p b oldStart else oldStart) r := by
    cases r
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact ⟨H₀,hH₀,fun _ ↦ rfl⟩
    · rw [ite_eq_left (show true = true from rfl), ite_eq_left (show true = true from rfl)]
      unfold Reoriented
      simpa only [Bool.true_eq, true_and] using
        exists_materialBoundaryOccurrenceHomeomorph_reverseCycle old oldStart p b H₀ hH₀
  obtain ⟨J₀,hJ₀,hCorners⟩ := hReorient rev
  exact ⟨hq,J₀,J₁,orbit,hJ₀,hCorners,hJ₁,hOrbit⟩

end LeanGeometry.Ilmanen1995
