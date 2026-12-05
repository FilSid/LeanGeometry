module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryEndpointPairing
public import LeanGeometry.Ilmanen1995.SlitBoundaryCycleSplice

/-! # The lifted endpoint table after adding two slit shores -/

namespace LeanGeometry.Ilmanen1995

open Function Set

variable {D S : Type} {X : Type*}

/-- The transported successor follows the four new joins and otherwise follows the old
successor. The two new shore flags choose the physical direction on each new interval. -/
public theorem slitBoundaryCycleSplice_endpoint_iff
    (p : Equiv.Perm D) {a b : D} (hab : a ≠ b) (e : D ⊕ Bool ≃ S)
    (start : D → Bool) (fresh : Bool → Bool) (endpoint : S × Bool → X) :
    (∀ z, endpoint (e z, !(Sum.elim start fresh z)) =
      endpoint (e (slitBoundaryCycleSplice p a b z),
        Sum.elim start fresh (slitBoundaryCycleSplice p a b z))) ↔
      (∀ d, p d ≠ a → p d ≠ b →
        endpoint (e (Sum.inl d), !start d) = endpoint (e (Sum.inl (p d)), start (p d))) ∧
      endpoint (e (Sum.inl (p.symm a)), !start (p.symm a)) =
        endpoint (e (Sum.inr false), fresh false) ∧
      endpoint (e (Sum.inr false), !fresh false) = endpoint (e (Sum.inl b), start b) ∧
      endpoint (e (Sum.inl (p.symm b)), !start (p.symm b)) =
        endpoint (e (Sum.inr true), fresh true) ∧
      endpoint (e (Sum.inr true), !fresh true) = endpoint (e (Sum.inl a), start a) := by
  classical
  constructor
  · intro h
    refine ⟨fun d ha hb ↦ ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [slitBoundaryCycleSplice_old p hab, ite_eq_right ha, ite_eq_right hb, Sum.elim_inl] using
        h (Sum.inl d)
    · simpa only [slitBoundaryCycleSplice_old p hab, Equiv.apply_symm_apply, ite_true,
        Sum.elim_inl, Sum.elim_inr] using h (Sum.inl (p.symm a))
    · simpa only [slitBoundaryCycleSplice_false, Sum.elim_inl, Sum.elim_inr] using h (Sum.inr false)
    · simpa only [slitBoundaryCycleSplice_old p hab, Equiv.apply_symm_apply, ite_eq_right hab.symm,
        ite_true, Sum.elim_inl, Sum.elim_inr] using h (Sum.inl (p.symm b))
    · simpa only [slitBoundaryCycleSplice_true p hab, Sum.elim_inl, Sum.elim_inr] using h (Sum.inr true)
  · rintro ⟨hOld, hFirst, hSecond, hThird, hFourth⟩ (d | c)
    · rw [slitBoundaryCycleSplice_old p hab]
      by_cases ha : p d = a
      · rw [ite_eq_left ha]
        have hd : d = p.symm a := by rw [← ha, p.symm_apply_apply]
        simpa only [hd, Sum.elim_inl, Sum.elim_inr] using hFirst
      rw [ite_eq_right ha]
      by_cases hb : p d = b
      · rw [ite_eq_left hb]
        have hd : d = p.symm b := by rw [← hb, p.symm_apply_apply]
        simpa only [hd, Sum.elim_inl, Sum.elim_inr] using hThird
      rw [ite_eq_right hb]
      exact hOld d ha hb
    · cases c
      · simpa only [slitBoundaryCycleSplice_false, Sum.elim_inl, Sum.elim_inr] using hSecond
      · simpa only [slitBoundaryCycleSplice_true p hab, Sum.elim_inl, Sum.elim_inr] using hFourth

variable {M : Type*} [TopologicalSpace M] {A : Set M}

local notation "I" => unitInterval

/-- On the actual successor boundary, a two-port endpoint table and the four lifted joins
realize the spliced orientation. The old direction is retained on every retained shore. The
permutation transports along the supplied enumeration of retained and new shores. -/
public theorem exists_materialShoreEndpointPairing_for_cycleSplice
    (p : Equiv.Perm D) {a b : D} (hab : a ≠ b) (e : D ⊕ Bool ≃ S)
    (start : D → Bool) (fresh : Bool → Bool)
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hTable : ∀ u : S × Bool, Nonempty (Bool ≃
      {v : S × Bool // materialShoreEndpoint lift v = materialShoreEndpoint lift u}))
    (hOld : ∀ d, p d ≠ a → p d ≠ b →
      materialShoreEndpoint lift (e (Sum.inl d), !start d) =
        materialShoreEndpoint lift (e (Sum.inl (p d)), start (p d)))
    (hFirst : materialShoreEndpoint lift (e (Sum.inl (p.symm a)), !start (p.symm a)) =
      materialShoreEndpoint lift (e (Sum.inr false), fresh false))
    (hSecond : materialShoreEndpoint lift (e (Sum.inr false), !fresh false) =
      materialShoreEndpoint lift (e (Sum.inl b), start b))
    (hThird : materialShoreEndpoint lift (e (Sum.inl (p.symm b)), !start (p.symm b)) =
      materialShoreEndpoint lift (e (Sum.inr true), fresh true))
    (hFourth : materialShoreEndpoint lift (e (Sum.inr true), !fresh true) =
      materialShoreEndpoint lift (e (Sum.inl a), start a)) :
    ∃ pair : Equiv.Perm (S × Bool), Involutive pair ∧ (∀ u, pair u ≠ u) ∧
      (∀ u v, materialShoreEndpoint lift v = materialShoreEndpoint lift u ↔
        v = u ∨ v = pair u) ∧
      (∀ z, pair (e z, !(Sum.elim start fresh z)) =
        (e (slitBoundaryCycleSplice p a b z),
          Sum.elim start fresh (slitBoundaryCycleSplice p a b z))) ∧
      (∀ z, pair (e z, Sum.elim start fresh z) =
        (e ((slitBoundaryCycleSplice p a b).symm z),
          !(Sum.elim start fresh ((slitBoundaryCycleSplice p a b).symm z)))) := by
  obtain ⟨pair, hInv, hFree, hPair⟩ := exists_materialShoreEndpointPairing lift hTable
  have hEnd := (slitBoundaryCycleSplice_endpoint_iff p hab e start fresh
    (materialShoreEndpoint lift)).mpr ⟨hOld, hFirst, hSecond, hThird, hFourth⟩
  let q := slitBoundaryCycleSplice p a b
  let t := Sum.elim start fresh
  have hStep (z : D ⊕ Bool) : pair (e z, !t z) = (e (q z), t (q z)) := by
    rcases (hPair _ _).mp (hEnd z).symm with hEq | hEq
    · have hz : q z = z := e.injective (congrArg Prod.fst hEq)
      have hFlag : t (q z) = !t z := congrArg Prod.snd hEq
      rw [hz] at hFlag
      exact ((Bool.not_eq_self _).mp hFlag.symm).elim
    · exact hEq.symm
  refine ⟨pair, hInv, hFree, hPair, hStep, fun z ↦ ?_⟩
  have hz := congrArg pair (hStep (q.symm z))
  simpa only [hInv _, q.apply_symm_apply] using hz.symm

end LeanGeometry.Ilmanen1995
