module

public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Choose

/-! # A fixed-point-free pairing of two-element fibers -/

namespace LeanGeometry.Ilmanen1995

open Function

variable {P X : Type*}

/-- An equivalence with the two Boolean values identifies the unique
other point in the same fiber. -/
public theorem existsUnique_other_of_bool_fiber (endpoint : P → X)
    (hTable : ∀ p : P, Nonempty (Bool ≃ {q : P // endpoint q = endpoint p}))
    (p : P) : ∃! q : P, q ≠ p ∧ endpoint q = endpoint p := by
  classical
  obtain ⟨e⟩ := hTable p
  let b := e.symm ⟨p, rfl⟩
  have hp : e b = ⟨p, rfl⟩ := e.apply_symm_apply _
  refine ⟨(e (!b)).val, ⟨?_, (e (!b)).property⟩, ?_⟩
  · intro h
    have hn := e.injective (Subtype.ext (h.trans (congrArg Subtype.val hp).symm))
    cases b <;> simp at hn
  · intro q hq
    let c := e.symm ⟨q, hq.2⟩
    have he : e c = ⟨q, hq.2⟩ := e.apply_symm_apply _
    have hn : c ≠ b := fun h ↦ hq.1 (congrArg Subtype.val (he.symm.trans ((congrArg e h).trans hp)))
    have hc : c = !b := (Bool.not_eq.mpr hn.symm).symm
    exact congrArg Subtype.val (he.symm.trans (congrArg e hc))

/-- Pair each point with the other point of its actual two-element
fiber. The orbits of the resulting involution are exactly those fibers. -/
public theorem exists_endpoint_pairing_of_bool_fibers (endpoint : P → X)
    (hTable : ∀ p : P, Nonempty (Bool ≃ {q : P // endpoint q = endpoint p})) :
    ∃ pair : Equiv.Perm P, Involutive pair ∧ (∀ p, pair p ≠ p) ∧
      ∀ p q, endpoint q = endpoint p ↔ q = p ∨ q = pair p := by
  classical
  let existsOther := existsUnique_other_of_bool_fiber endpoint hTable
  choose partner hPartner hUnique using existsOther
  have hInv : Involutive partner := by
    intro p
    exact (hUnique (partner p) p ⟨(hPartner p).1.symm, (hPartner p).2.symm⟩).symm
  refine ⟨hInv.toPerm partner, hInv, fun p ↦ (hPartner p).1, ?_⟩
  intro p q
  change _ ↔ q = p ∨ q = partner p
  constructor
  · intro h
    by_cases he : q = p
    · exact Or.inl he
    · exact Or.inr (hUnique p q ⟨he, h⟩)
  · rintro (rfl | rfl)
    · rfl
    · exact (hPartner p).2

end LeanGeometry.Ilmanen1995
