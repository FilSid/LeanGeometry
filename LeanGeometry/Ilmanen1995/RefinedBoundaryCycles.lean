module

public import LeanGeometry.Ilmanen1995.RefinedCyclicSuccessor
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges

/-! # Contracting ordered subdivisions of actual boundary walks -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

variable {D : Type*}

/-- A relation class is preserved by every integral step of a permutation
whose single steps preserve it. -/
private theorem sameCycle_invariant_of_step (p : Perm D) (P : D → Prop)
    (hP : ∀ u, P (p u) ↔ P u) {u v : D} (h : p.SameCycle u v) (hu : P u) : P v := by
  let U := {x | P x}
  obtain ⟨k,hk⟩ := h
  exact hk ▸ ((p.bijOn hP).perm_zpow k).mapsTo (show u ∈ U from hu)

private theorem refinedChordSuccessor_first_sameCycle (p : Perm D) (n : D → ℕ)
    (hn : ∀ d, 0 < n d) (d : D) (j : Fin (n d)) :
    (refinedChordSuccessor p n hn).SameCycle (⟨d,⟨0,hn d⟩⟩ : Σ i, Fin (n i)) ⟨d,j⟩ := by
  let q := refinedChordSuccessor p n hn
  have reach (k : ℕ) (hk : k < n d) :
      q.SameCycle (⟨d,⟨0,hn d⟩⟩ : Σ i, Fin (n i)) ⟨d,⟨k,hk⟩⟩ := by
    induction k with
    | zero => exact Perm.SameCycle.refl q _
    | succ k ih =>
      have hLess : k < n d := Nat.lt_of_succ_lt hk
      have hStep : q ⟨d,⟨k,hLess⟩⟩ = ⟨d,⟨k+1,hk⟩⟩ := by
        rw [refinedChordSuccessor_apply, dite_eq_left hk]
      rw [← hStep, Perm.sameCycle_apply_right]
      exact ih hLess
  exact reach j.val j.isLt

/-- Breaking each directed interval into a nonempty ordered chain
preserves exactly the cycle relation under projection to the original
interval. This includes a singleton old cycle and any chain of length one. -/
public theorem refinedChordSuccessor_sameCycle_iff (p : Perm D) (n : D → ℕ)
    (hn : ∀ d, 0 < n d) (z w : Σ i, Fin (n i)) :
    (refinedChordSuccessor p n hn).SameCycle z w ↔ p.SameCycle z.1 w.1 := by
  let q := refinedChordSuccessor p n hn
  let first (i : D) : Σ i, Fin (n i) := ⟨i,⟨0,hn i⟩⟩
  have hFirst (u : Σ i, Fin (n i)) : q.SameCycle (first u.1) u :=
    refinedChordSuccessor_first_sameCycle p n hn u.1 u.2
  have hNext (u : Σ i, Fin (n i)) : p.SameCycle u.1 (q u).1 := by
    rcases u with ⟨i,j⟩
    by_cases hj : j.val+1 < n i
    · rw [refinedChordSuccessor_apply, dite_eq_left hj]
    · rw [refinedChordSuccessor_apply, dite_eq_right hj]
      exact p.sameCycle_apply_right.mpr (Perm.SameCycle.refl p i)
  have hWrap (i : D) : q.SameCycle (first i) (first (p i)) := by
    let last : Fin (n i) := ⟨n i - 1, by have := hn i; omega⟩
    have hLast : ¬last.val+1 < n i := by dsimp [last]; have := hn i; omega
    have hStep : q ⟨i,last⟩ = first (p i) := by
      rw [refinedChordSuccessor_apply, dite_eq_right hLast]
    rw [← hStep, Perm.sameCycle_apply_right]
    exact hFirst ⟨i,last⟩
  constructor
  · exact fun h ↦ sameCycle_invariant_of_step q (fun u ↦ p.SameCycle z.1 u.1)
      (fun u ↦ ⟨fun hu ↦ hu.trans (hNext u).symm, fun hu ↦ hu.trans (hNext u)⟩) h
      (Perm.SameCycle.refl p _)
  · intro h
    have hCoarse : q.SameCycle (first z.1) (first w.1) :=
      sameCycle_invariant_of_step p (fun u ↦ q.SameCycle (first z.1) (first u))
        (fun u ↦ ⟨fun hu ↦ hu.trans (hWrap u).symm, fun hu ↦ hu.trans (hWrap u)⟩) h
        (Perm.SameCycle.refl q _)
    exact (hFirst z).symm.trans (hCoarse.trans (hFirst w))

/-- The refined and unrefined cycle sets have a canonical equivalence
whose readout forgets the position within each ordered chain. -/
@[expose] public noncomputable def refinedChordSuccessor_orbitEquiv (p : Perm D) (n : D → ℕ)
    (hn : ∀ d, 0 < n d) :
    EdgeSideOrbit (refinedChordSuccessor p n hn) ≃ EdgeSideOrbit p := by
  let q := refinedChordSuccessor p n hn
  let f : EdgeSideOrbit q → EdgeSideOrbit p :=
    Quotient.lift (fun z ↦ edgeSideOrbitOf p z.1)
      (fun z w h ↦ Quotient.sound ((refinedChordSuccessor_sameCycle_iff p n hn z w).mp h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c d h
    obtain ⟨z,rfl⟩ := Quotient.exists_rep c
    obtain ⟨w,rfl⟩ := Quotient.exists_rep d
    apply Quotient.sound
    exact (refinedChordSuccessor_sameCycle_iff p n hn z w).mpr (Quotient.exact h)
  · intro c
    obtain ⟨d,rfl⟩ := Quotient.exists_rep c
    exact ⟨edgeSideOrbitOf q ⟨d,⟨0,hn d⟩⟩,rfl⟩

@[simp] public theorem refinedChordSuccessor_orbitEquiv_apply (p : Perm D) (n : D → ℕ)
    (hn : ∀ d, 0 < n d) (z : Σ d, Fin (n d)) :
    refinedChordSuccessor_orbitEquiv p n hn
      (edgeSideOrbitOf (refinedChordSuccessor p n hn) z) = edgeSideOrbitOf p z.1 := by rfl

end LeanGeometry.Ilmanen1995
