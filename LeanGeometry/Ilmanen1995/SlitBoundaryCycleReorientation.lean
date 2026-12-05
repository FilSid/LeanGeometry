module

public import LeanGeometry.Ilmanen1995.MaterialBoundarySplicePairing

/-! # Reorienting one old boundary cycle before a slit splice -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

variable {D : Type}

open scoped Classical in
/-- Reverse the traversal on the cycle of `b`, retaining every other
successor unchanged. The underlying shore labels are unchanged. -/
@[expose] public noncomputable def slitBoundaryCycleReverse (p : Perm D) (b : D) : Perm D where
  toFun d := if p.SameCycle b d then p.symm d else p d
  invFun d := if p.SameCycle b d then p d else p.symm d
  left_inv d := by
    by_cases h : p.SameCycle b d
    · simp only [ite_eq_left h, ite_eq_left (Perm.sameCycle_symm_apply_right.mpr h), p.apply_symm_apply]
    · have h' : ¬p.SameCycle b (p d) := fun hd ↦ h (Perm.sameCycle_apply_right.mp hd)
      simp only [ite_eq_right h, ite_eq_right h', p.symm_apply_apply]
  right_inv d := by
    by_cases h : p.SameCycle b d
    · simp only [ite_eq_left h, ite_eq_left (Perm.sameCycle_apply_right.mpr h), p.symm_apply_apply]
    · have h' : ¬p.SameCycle b (p.symm d) := fun hd ↦ h (Perm.sameCycle_symm_apply_right.mp hd)
      simp only [ite_eq_right h, ite_eq_right h', p.apply_symm_apply]

open scoped Classical in
/-- Toggle the starting endpoint flag on exactly the reversed cycle. -/
@[expose] public noncomputable def slitBoundaryCycleReverseStart (p : Perm D) (b : D)
    (start : D → Bool) (d : D) : Bool :=
  if p.SameCycle b d then !start d else start d

private theorem sameCycle_of_related_steps (p q : Perm D)
    (hStep : ∀ d, p.SameCycle d (q d)) {d u : D} (h : q.SameCycle d u) : p.SameCycle d u := by
  let B := {z | p.SameCycle d z}
  have hB (v : D) : q v ∈ B ↔ v ∈ B :=
    ⟨fun hv ↦ hv.trans (hStep v).symm, fun hv ↦ hv.trans (hStep v)⟩
  obtain ⟨k, hk⟩ := h
  exact hk ▸ ((q.bijOn hB).perm_zpow k).mapsTo (show d ∈ B from Perm.SameCycle.refl p d)

/-- A reversal changes traversal but preserves the exact cycle partition. -/
public theorem slitBoundaryCycleReverse_sameCycle_iff (p : Perm D) (b d u : D) :
    (slitBoundaryCycleReverse p b).SameCycle d u ↔ p.SameCycle d u := by
  classical
  let q := slitBoundaryCycleReverse p b
  refine ⟨sameCycle_of_related_steps p q (fun v ↦ ?_),
    sameCycle_of_related_steps q p (fun v ↦ ?_)⟩
  · by_cases h : p.SameCycle b v
    · have hq : q v = p.symm v := by simp [q, slitBoundaryCycleReverse, h]
      rw [hq, Perm.sameCycle_symm_apply_right]
    · have hq : q v = p v := by simp [q, slitBoundaryCycleReverse, h]
      rw [hq, Perm.sameCycle_apply_right]
  · by_cases h : p.SameCycle b v
    · have hq : q.symm v = p v := by simp [q, slitBoundaryCycleReverse, h]
      rw [← hq, Perm.sameCycle_symm_apply_right]
    · have hq : q v = p v := by simp [q, slitBoundaryCycleReverse, h]
      rw [← hq, Perm.sameCycle_apply_right]

/-- The reversed old traversal still reads the exact same lifted endpoint
pairing. An old join on the reversed cycle is followed backwards. -/
public theorem materialBoundaryOrientation_reverseCycle_step
    (pair : D × Bool → D × Bool) (hInv : Involutive pair)
    (p : Perm D) (b : D) (start : D → Bool)
    (hStep : ∀ d, pair (d, !start d) = (p d, start (p d))) (d : D) :
    let q := slitBoundaryCycleReverse p b
    let newStart := slitBoundaryCycleReverseStart p b start
    pair (d, !newStart d) = (q d, newStart (q d)) := by
  classical
  intro q newStart
  by_cases hd : p.SameCycle b d
  · have hPrev := congrArg pair (hStep (p.symm d))
    simp only [hInv _, p.apply_symm_apply] at hPrev
    have hq : q d = p.symm d := by simp [q, slitBoundaryCycleReverse, hd]
    rw [hq]
    simpa [newStart, slitBoundaryCycleReverseStart, hd, Perm.sameCycle_symm_apply_right] using hPrev.symm
  · have hpd : ¬p.SameCycle b (p d) := by simpa only [Perm.sameCycle_apply_right] using hd
    have hq : q d = p d := by simp [q, slitBoundaryCycleReverse, hd]
    rw [hq]
    simpa [newStart, slitBoundaryCycleReverseStart, hd, hpd] using hStep d

variable {M : Type*} [TopologicalSpace M] {A : Set M} {S : Type}

local notation "I" => unitInterval

/-- The two distinct old boundary cycles can be spliced in either actual
matching of the right-hand ports. When necessary the second old cycle is
reversed before the splice. Its outgoing visit then becomes its old
predecessor, referring to precisely the same material corner.

The shore flags orient the false shore from the first cut endpoint to the
second and the true shore back. The four hypotheses give equalities in
the actual lifted endpoint table after the cut. -/
public theorem materialShoreEndpoint_cycleSplice_of_mixed_joins
    (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b) (e : D ⊕ Bool ≃ S)
    (start : D → Bool) (fresh : Bool → Bool) (rev : Bool)
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hOld : ∀ d, p d ≠ a → p d ≠ b →
      materialShoreEndpoint lift (e (Sum.inl d), !start d) =
        materialShoreEndpoint lift (e (Sum.inl (p d)), start (p d)))
    (hLeftIn : materialShoreEndpoint lift (e (Sum.inl (p.symm a)), !start (p.symm a)) =
      materialShoreEndpoint lift (e (Sum.inr false), fresh false))
    (hLeftOut : materialShoreEndpoint lift (e (Sum.inr true), !fresh true) =
      materialShoreEndpoint lift (e (Sum.inl a), start a))
    (hRightIn : materialShoreEndpoint lift (e (Sum.inr false), !fresh false) =
      if rev then materialShoreEndpoint lift (e (Sum.inl (p.symm b)), !start (p.symm b))
      else materialShoreEndpoint lift (e (Sum.inl b), start b))
    (hRightOut : materialShoreEndpoint lift (e (Sum.inr true), fresh true) =
      if rev then materialShoreEndpoint lift (e (Sum.inl b), start b)
      else materialShoreEndpoint lift (e (Sum.inl (p.symm b)), !start (p.symm b))) :
    let q := if rev then slitBoundaryCycleReverse p b else p
    let f := if rev then slitBoundaryCycleReverseStart p b start else start
    let b' := if rev then p.symm b else b
    ¬q.SameCycle a b' ∧
      ∀ z, materialShoreEndpoint lift (e z, !(Sum.elim f fresh z)) =
        materialShoreEndpoint lift (e (slitBoundaryCycleSplice q a b' z),
          Sum.elim f fresh (slitBoundaryCycleSplice q a b' z)) := by
  classical
  cases rev
  · change ¬p.SameCycle a b ∧ _
    have hne : a ≠ b := fun h ↦ hab (h ▸ Perm.SameCycle.refl p a)
    refine ⟨hab, (slitBoundaryCycleSplice_endpoint_iff p hne
      e start fresh (materialShoreEndpoint lift)).mpr
      ⟨hOld, hLeftIn, hRightIn, hRightOut.symm, hLeftOut⟩⟩
  · let q := slitBoundaryCycleReverse p b
    let f := slitBoundaryCycleReverseStart p b start
    let b' := p.symm b
    change ¬q.SameCycle a b' ∧ _
    have hqab : ¬q.SameCycle a b' := by
      rw [slitBoundaryCycleReverse_sameCycle_iff]
      simpa only [b', Perm.sameCycle_symm_apply_right] using hab
    have hqne : a ≠ b' := fun h ↦ hqab (h ▸ Perm.SameCycle.refl q a)
    have hna : ¬p.SameCycle b a := fun h ↦ hab h.symm
    have hnb : p.SameCycle b b := Perm.SameCycle.refl p b
    have hqA : q.symm a = p.symm a := by simp [q, slitBoundaryCycleReverse, hna]
    have hqB : q.symm b' = b := by simp [q, b', slitBoundaryCycleReverse, hnb]
    refine ⟨hqab, (slitBoundaryCycleSplice_endpoint_iff q hqne e f fresh
      (materialShoreEndpoint lift)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro d hdA hdB
      by_cases hd : p.SameCycle b d
      · have hqd : q d = p.symm d := by simp [q, slitBoundaryCycleReverse, hd]
        have hOldA : p (p.symm d) ≠ a := by
          rw [p.apply_symm_apply]
          exact fun he ↦ hna (he ▸ hd)
        have hOldB : p (p.symm d) ≠ b := by
          rw [p.apply_symm_apply]
          exact fun he ↦ hdB (hqd.trans (congrArg p.symm he))
        rw [hqd]
        simpa [f, slitBoundaryCycleReverseStart, hd] using (hOld (p.symm d) hOldA hOldB).symm
      · have hqd : q d = p d := by simp [q, slitBoundaryCycleReverse, hd]
        have hStepB : p d ≠ b := by
          intro h
          have hc : p.SameCycle b (p d) := h.symm ▸ hnb
          exact hd (Perm.sameCycle_apply_right.mp hc)
        rw [hqd] at hdA ⊢
        simpa [f, slitBoundaryCycleReverseStart, hd] using hOld d hdA hStepB
    · rw [hqA]
      simpa [f, slitBoundaryCycleReverseStart, hna] using hLeftIn
    · simpa [f, b', slitBoundaryCycleReverseStart, hnb] using hRightIn
    · rw [hqB]
      simpa [f, slitBoundaryCycleReverseStart, hnb] using hRightOut.symm
    · simpa [f, slitBoundaryCycleReverseStart, hna] using hLeftOut

end LeanGeometry.Ilmanen1995
