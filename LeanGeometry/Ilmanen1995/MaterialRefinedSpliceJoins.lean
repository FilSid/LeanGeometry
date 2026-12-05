module

public import LeanGeometry.Ilmanen1995.SlitBoundaryRefinedSplice
public import LeanGeometry.Ilmanen1995.MaterialBoundaryExactEndpointTable

/-! # Reading a refined splice on the actual lifted material shores -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

local notation "I" => unitInterval

variable {M : Type*} [TopologicalSpace M] {A : Set M} {D S : Type}

/-- The endpoint joins of a coarse material splice transfer to the actual
positive shore chains. The coarse shore is read at the first and last
fine intervals in its physical direction. Internal fine joins retain
their original lifted visits. The coarse join hypothesis may already
come from reversing one of the old cycles. -/
public theorem materialShoreEndpoint_refinedSplice_joins_of_coarse
    (p : Perm D) {a b : D} (hab : a ≠ b) (l : Bool → ℕ) (hl : ∀ s, 0 < l s)
    (e : D ⊕ (Σ s : Bool, Fin (l s)) ≃ S)
    (coarse : (D ⊕ Bool) → I → ↥(MaterialCutOpen.boundary A))
    (fine : S → I → ↥(MaterialCutOpen.boundary A))
    (start : D ⊕ Bool → Bool) (startFine : D ⊕ (Σ s : Bool, Fin (l s)) → Bool)
    (hFirst : ∀ u, materialShoreEndpoint coarse (u, start u) =
      materialShoreEndpoint fine
        (e (slitBoundaryRefinedSpliceFirst l hl u), startFine (slitBoundaryRefinedSpliceFirst l hl u)))
    (hLast : ∀ u, materialShoreEndpoint coarse (u, !start u) =
      materialShoreEndpoint fine
        (e (slitBoundaryRefinedSpliceLast l hl u), !startFine (slitBoundaryRefinedSpliceLast l hl u)))
    (hInternal : ∀ s (i : Fin (l s)) (h : i.val+1 < l s),
      materialShoreEndpoint fine (e (Sum.inr ⟨s,i⟩), !startFine (Sum.inr ⟨s,i⟩)) =
      materialShoreEndpoint fine
        (e (Sum.inr ⟨s,⟨i.val+1,h⟩⟩), startFine (Sum.inr ⟨s,⟨i.val+1,h⟩⟩)))
    (hJoin : ∀ u, materialShoreEndpoint coarse (u, !start u) =
      materialShoreEndpoint coarse (slitBoundaryCycleSplice p a b u, start (slitBoundaryCycleSplice p a b u))) :
    ∀ z, materialShoreEndpoint fine (e z, !startFine z) =
      materialShoreEndpoint fine
        (e (slitBoundaryRefinedSplice p a b l hl z), startFine (slitBoundaryRefinedSplice p a b l hl z)) := by
  let next := slitBoundaryRefinedSplice p a b l hl
  let q := slitBoundaryCycleSplice p a b
  let first := slitBoundaryRefinedSpliceFirst (D := D) l hl
  let last := slitBoundaryRefinedSpliceLast (D := D) l hl
  have joinLast (u : D ⊕ Bool) :
      materialShoreEndpoint fine (e (last u), !startFine (last u)) =
        materialShoreEndpoint fine (e (next (last u)), startFine (next (last u))) := by
    have hNext : next (last u) = first (q u) := slitBoundaryRefinedSplice_last_to_first p hab l hl u
    rw [hNext]
    exact (hLast u).symm.trans ((hJoin u).trans (hFirst (q u)))
  rintro (d | ⟨s,i⟩)
  · exact joinLast (Sum.inl d)
  · by_cases hi : i.val+1 < l s
    · rw [slitBoundaryRefinedSplice_shore p hab, dite_eq_left hi]
      exact hInternal s i hi
    · have hLastRank : i.val = l s-1 := by have := i.isLt; omega
      have he : Sum.inr (⟨s,i⟩ : Σ s, Fin (l s)) = last (Sum.inr s) := by
        exact congrArg (Sum.inr ∘ Sigma.mk s) (Fin.ext hLastRank)
      rw [he]
      exact joinLast (Sum.inr s)

section Homeomorphism

variable {E : Type} [TopologicalSpace S] [DiscreteTopology S]

/-- A specified successor respecting the actual oriented endpoint joins
gives the same material homeomorphism as an existing exact occurrence
presentation. The new enumeration and orientation may differ. This
applies to a refined splice once the internal refined joins have been
verified. -/
public theorem exists_materialBoundaryOccurrenceHomeomorph_of_chosen_joins
    (e : E ≃ S) (next : Perm E) (start : E → Bool)
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hJoin : ∀ z, materialShoreEndpoint lift (e z, !start z) =
      materialShoreEndpoint lift (e (next z), start (next z)))
    (other : S → Bool) (alt : Perm S)
    (H : SlitBoundaryOccurrence alt ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ d t, H (slitBoundaryPoint alt d t) = slitDirectedEdgePath lift (d, other d) t) :
    ∃ J : SlitBoundaryOccurrence (e.permCongr next) ≃ₜ ↥(MaterialCutOpen.boundary A),
      ∀ z t, J (slitBoundaryPoint (e.permCongr next) (e z) t) =
        slitDirectedEdgePath lift (e z, start z) t := by
  let q := e.permCongr next
  let f := start ∘ e.symm
  obtain ⟨pair, hInv, _, hPair⟩ := exists_materialShoreEndpointPairing lift
    (materialShoreEndpoint_two_ports_of_occurrenceHomeomorph lift other alt H hH)
  have hStep (g : S → Bool) (r : Perm S)
      (hr : ∀ d, materialShoreEndpoint lift (d, !g d) = materialShoreEndpoint lift (r d, g (r d)))
      (d : S) : pair (d, !g d) = (r d, g (r d)) := by
    rcases (hPair _ _).mp (hr d).symm with he | he
    · have hd : r d = d := congrArg Prod.fst he
      have hf : g (r d) = !g d := congrArg Prod.snd he
      rw [hd] at hf
      exact ((Bool.not_eq_self _).mp hf.symm).elim
    · exact he.symm
  have hq : ∀ d, pair (d, !f d) = (q d, f (q d)) := by
    apply hStep
    intro d
    obtain ⟨z,rfl⟩ := e.surjective d
    simpa only [q, f, Equiv.permCongr_apply, e.symm_apply_apply, Function.comp_apply] using hJoin z
  have hStart (d : S) : slitDirectedEdgePath lift (d, other d) 0 =
      materialShoreEndpoint lift (d, other d) := by
    cases other d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hFinish (d : S) : slitDirectedEdgePath lift (d, other d) 1 =
      materialShoreEndpoint lift (d, !other d) := by
    cases other d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hAlt : ∀ d, pair (d, !other d) = (alt d, other (alt d)) := by
    apply hStep
    intro d
    rw [← hFinish, ← hStart, ← hH, ← hH, slitBoundaryPoint_end]
    rfl
  obtain ⟨K, hK⟩ := exists_materialBoundaryOrientation_homeomorph pair hInv f other q alt hq hAlt
  refine ⟨K.trans H, fun z t ↦ ?_⟩
  change H (K (slitBoundaryPoint q (e z) t)) = _
  rw [hK, hH]
  have hf : f (e z) = start z := by simp [f]
  rw [← hf]
  cases f (e z) <;> cases other (e z) <;> simp [slitDirectedEdgePath]

end Homeomorphism

end LeanGeometry.Ilmanen1995
