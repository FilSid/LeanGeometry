module

public import LeanGeometry.Ilmanen1995.SlitBoundaryCycleReorientation

/-! # Choosing the splice orientation from the actual mixed endpoints -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

local notation "I" => unitInterval

variable {M : Type*} [TopologicalSpace M] {A : Set M} {D : Type}

private theorem boolEquiv_true_eq_not_false (e : Bool ≃ Bool) :
    e true = !(e false) := by
  exact (Bool.not_eq.mpr (fun h ↦ Bool.false_ne_true (e.injective h))).symm

/-- Two distinct pairs of literal lifted endpoint values with the same
set determine an exact matching of their two flags. -/
public theorem exists_materialEndpointTable_equiv
    (old new : Bool → ↥(MaterialCutOpen.boundary A))
    (hOld : Injective old) (hNew : Injective new) (hRange : range old = range new) :
    ∃ e : Bool ≃ Bool, ∀ s, new (e s) = old s := by
  let oldRange := Equiv.ofInjective old hOld
  let newRange := Equiv.ofInjective new hNew
  let rangeEq : (range old : Set _) ≃ (range new : Set _) :=
    Equiv.subtypeEquivRight (fun u ↦ show u ∈ range old ↔ u ∈ range new by rw [hRange])
  let e := (oldRange.trans rangeEq).trans newRange.symm
  refine ⟨e, fun s ↦ ?_⟩
  exact congrArg Subtype.val (newRange.apply_symm_apply (rangeEq (oldRange s)))

/-- Choose the true splice orientation from the two endpoint tables.
Both compressed new shores are parametrized from the first physical tip
to the second. At each tip the table matches its incoming old port
(false) and outgoing old port (true) to the two actual new shores.
The first table orders the new shore labels. The second determines
whether the old cycle through `b` must be reversed. -/
public theorem materialShoreEndpoint_cycleSplice_of_endpoint_tables
    (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b) (start : D → Bool)
    (retained : D → I → ↥(MaterialCutOpen.boundary A))
    (shore : Bool → I → ↥(MaterialCutOpen.boundary A)) (left right : Bool ≃ Bool)
    (hOld : ∀ d, p d ≠ a → p d ≠ b →
      materialShoreEndpoint retained (d, !start d) =
        materialShoreEndpoint retained (p d, start (p d)))
    (hLeft : ∀ s, shore (left s) 0 = materialShoreEndpoint retained
      (if s then (a, start a) else (p.symm a, !start (p.symm a))))
    (hRight : ∀ s, shore (right s) 1 = materialShoreEndpoint retained
      (if s then (b, start b) else (p.symm b, !start (p.symm b)))) :
    let rev := decide (right false = left false)
    let q := if rev then slitBoundaryCycleReverse p b else p
    let f := if rev then slitBoundaryCycleReverseStart p b start else start
    let b' := if rev then p.symm b else b
    let lift := Sum.elim retained (shore ∘ left)
    let flags := Sum.elim f (fun s : Bool ↦ s)
    ¬q.SameCycle a b' ∧
      ∀ z, materialShoreEndpoint lift (z, !flags z) =
        materialShoreEndpoint lift (slitBoundaryCycleSplice q a b' z, flags (slitBoundaryCycleSplice q a b' z)) := by
  intro rev q f b' lift flags
  have hLeftIn : materialShoreEndpoint lift (Sum.inl (p.symm a), !start (p.symm a)) =
      materialShoreEndpoint lift (Sum.inr false, false) := (hLeft false).symm
  have hLeftOut : materialShoreEndpoint lift (Sum.inr true, !true) =
      materialShoreEndpoint lift (Sum.inl a, start a) := hLeft true
  have hold (d : D) (ha : p d ≠ a) (hb : p d ≠ b) :
      materialShoreEndpoint lift (Sum.inl d, !start d) =
        materialShoreEndpoint lift (Sum.inl (p d), start (p d)) := hOld d ha hb
  have hRightIn : materialShoreEndpoint lift (Sum.inr false, !false) =
      if rev then materialShoreEndpoint lift (Sum.inl (p.symm b), !start (p.symm b))
      else materialShoreEndpoint lift (Sum.inl b, start b) := by
    have hView : materialShoreEndpoint lift (Sum.inr false, !false) = shore (left false) 1 := rfl
    rw [hView]
    by_cases he : right false = left false
    · have hr : rev = true := decide_eq_true he
      rw [hr, ite_eq_left rfl, ← he]
      exact hRight false
    · have hr : rev = false := decide_eq_false he
      have he' : right true = left false := (boolEquiv_true_eq_not_false right).trans (Bool.not_eq.mpr he)
      rw [hr, ite_eq_right Bool.false_ne_true, ← he']
      exact hRight true
  have hRightOut : materialShoreEndpoint lift (Sum.inr true, true) =
      if rev then materialShoreEndpoint lift (Sum.inl b, start b)
      else materialShoreEndpoint lift (Sum.inl (p.symm b), !start (p.symm b)) := by
    have hView : materialShoreEndpoint lift (Sum.inr true, true) = shore (left true) 1 := rfl
    rw [hView]
    by_cases he : right false = left false
    · have hr : rev = true := decide_eq_true he
      have he' : right true = left true := by
        rw [boolEquiv_true_eq_not_false right, boolEquiv_true_eq_not_false left, he]
      rw [hr, ite_eq_left rfl, ← he']
      exact hRight true
    · have hr : rev = false := decide_eq_false he
      have he' : left true = right false :=
        (boolEquiv_true_eq_not_false left).trans (Bool.not_eq.mpr (Ne.symm he))
      rw [hr, ite_eq_right Bool.false_ne_true, he']
      exact hRight false
  exact materialShoreEndpoint_cycleSplice_of_mixed_joins p hab
    (Equiv.refl (D ⊕ Bool)) start id rev lift hold hLeftIn hLeftOut hRightIn hRightOut

end LeanGeometry.Ilmanen1995
