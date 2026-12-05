module

public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
import Mathlib.Data.Fintype.Card

/-! # Splicing two distinct boundary cycles with the two slit shores -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

variable {D : Type*}

/-- Cut immediately before the two old outgoing visits. The inserted false
shore goes from the first visit to the second, and the true shore returns. -/
@[expose] public noncomputable def slitBoundaryCycleSplice (p : Perm D) (a b : D) : Perm (D ⊕ Bool) := by
  classical
  exact ((p.sumCongr (swap false true)).trans
    (swap (Sum.inl a) (Sum.inr false))).trans (swap (Sum.inl b) (Sum.inr true))

open scoped Classical in
/-- An old successor is unchanged unless it enters one of the cut visits. -/
public theorem slitBoundaryCycleSplice_old (p : Perm D) {a b : D} (hab : a ≠ b) (d : D) :
    slitBoundaryCycleSplice p a b (Sum.inl d) =
      if p d = a then Sum.inr false else if p d = b then Sum.inr true else Sum.inl (p d) := by
  classical
  by_cases hₐ : p d = a <;> by_cases hᵦ : p d = b
  · exact (hab (hₐ.symm.trans hᵦ)).elim
  · simp [slitBoundaryCycleSplice, swap_apply_def, hₐ]
  · simp [slitBoundaryCycleSplice, swap_apply_def, hᵦ, hab.symm]
  · simp [slitBoundaryCycleSplice, swap_apply_def, hₐ, hᵦ]

/-- The false shore's terminal visit is the second old outgoing visit. -/
@[simp] public theorem slitBoundaryCycleSplice_false (p : Perm D) (a b : D) :
    slitBoundaryCycleSplice p a b (Sum.inr false) = Sum.inl b := by
  classical
  simp [slitBoundaryCycleSplice, swap_apply_def]

/-- The true shore's terminal visit is the first old outgoing visit. -/
@[simp] public theorem slitBoundaryCycleSplice_true (p : Perm D) {a b : D} (hab : a ≠ b) :
    slitBoundaryCycleSplice p a b (Sum.inr true) = Sum.inl a := by
  classical
  simp [slitBoundaryCycleSplice, swap_apply_def, hab]

/-- Existing endpoint agreements and the four actual shore endpoint
identifications provide all the new continuation agreements. -/
public theorem slitBoundaryCycleSplice_path_end
    {X : Type*} (p : Perm D) {a b : D} (hab : a ≠ b)
    (path : D → unitInterval → X) (shore : Bool → unitInterval → X)
    (hPath : ∀ d, path d 1 = path (p d) 0)
    (hFalseStart : shore false 0 = path a 0) (hFalseEnd : shore false 1 = path b 0)
    (hTrueStart : shore true 0 = path b 0) (hTrueEnd : shore true 1 = path a 0) :
    ∀ d, Sum.elim path shore d 1 =
      Sum.elim path shore (slitBoundaryCycleSplice p a b d) 0 := by
  classical
  rintro (d | d)
  · rw [slitBoundaryCycleSplice_old p hab]
    by_cases ha : p d = a
    · rw [ite_eq_left ha]
      exact (hPath d).trans (ha.symm ▸ hFalseStart.symm)
    rw [ite_eq_right ha]
    by_cases hb : p d = b
    · rw [ite_eq_left hb]
      exact (hPath d).trans (hb.symm ▸ hTrueStart.symm)
    · rw [ite_eq_right hb]
      exact hPath d
  · cases d
    · rw [slitBoundaryCycleSplice_false]
      exact hFalseEnd
    · rw [slitBoundaryCycleSplice_true p hab]
      exact hTrueEnd

/-- For the purpose of comparing old cycles, both new shores belong to the
component of the first cut visit after the splice. -/
@[expose] public def slitBoundarySpliceAnchor (a : D) : D ⊕ Bool → D :=
  Sum.elim id (fun _ ↦ a)

private theorem orbit_eq_iff (p : Perm D) {x y : D} :
    edgeSideOrbitOf p x = edgeSideOrbitOf p y ↔ p.SameCycle x y := by
  change Quotient.mk (Perm.SameCycle.setoid p) x = Quotient.mk _ y ↔ _
  exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

private noncomputable def spliceCode (p : Perm D) (a b : D) (z : D ⊕ Bool) : EdgeSideOrbit p := by
  classical
  let c := edgeSideOrbitOf p (slitBoundarySpliceAnchor a z)
  exact if c = edgeSideOrbitOf p b then edgeSideOrbitOf p a else c

private theorem spliceCode_eq_iff (p : Perm D) {a b : D}
    (z w : D ⊕ Bool) :
    spliceCode p a b z = spliceCode p a b w ↔
      p.SameCycle (slitBoundarySpliceAnchor a z) (slitBoundarySpliceAnchor a w) ∨
      ((p.SameCycle (slitBoundarySpliceAnchor a z) a ∨ p.SameCycle (slitBoundarySpliceAnchor a z) b) ∧
       (p.SameCycle (slitBoundarySpliceAnchor a w) a ∨ p.SameCycle (slitBoundarySpliceAnchor a w) b)) := by
  classical
  simp only [← orbit_eq_iff]
  unfold spliceCode
  by_cases hz : edgeSideOrbitOf p (slitBoundarySpliceAnchor a z) = edgeSideOrbitOf p b
  · by_cases hw : edgeSideOrbitOf p (slitBoundarySpliceAnchor a w) = edgeSideOrbitOf p b
    · simp [hz, hw]
    · simp [hz, hw, show edgeSideOrbitOf p b ≠ edgeSideOrbitOf p (slitBoundarySpliceAnchor a w) from Ne.symm hw, eq_comm]
  · by_cases hw : edgeSideOrbitOf p (slitBoundarySpliceAnchor a w) = edgeSideOrbitOf p b
    · simp [hz, hw, eq_comm]
    · simp only [hz, hw, ite_false, or_false]
      exact ⟨Or.inl, fun h ↦ h.elim id (fun h ↦ h.1.trans h.2.symm)⟩

private theorem spliceCode_successor (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b)
    (z : D ⊕ Bool) :
    spliceCode p a b (slitBoundaryCycleSplice p a b z) = spliceCode p a b z := by
  classical
  have hne : a ≠ b := fun h ↦ hab (h ▸ Perm.SameCycle.refl p a)
  have hOrb : edgeSideOrbitOf p a ≠ edgeSideOrbitOf p b := fun h ↦ hab (Quotient.exact h)
  have hCode (d : D) :
      spliceCode p a b (Sum.inl (p d)) = spliceCode p a b (Sum.inl d) := by
    exact congrArg (fun c : EdgeSideOrbit p ↦
      if c = edgeSideOrbitOf p b then edgeSideOrbitOf p a else c)
      (edgeSideOrbitOf_successor p d)
  cases z with
  | inl d =>
    rw [slitBoundaryCycleSplice_old p hne]
    by_cases ha : p d = a
    · rw [ite_eq_left ha, ← hCode d, ha]
      rfl
    rw [ite_eq_right ha]
    by_cases hb : p d = b
    · rw [ite_eq_left hb, ← hCode d, hb]
      simp [spliceCode, slitBoundarySpliceAnchor, hOrb]
    · rw [ite_eq_right hb]
      exact hCode d
  | inr s =>
    cases s
    · simp [spliceCode, slitBoundarySpliceAnchor, hOrb]
    · rw [slitBoundaryCycleSplice_true p hne]
      rfl

private theorem sameCycle_step {P : Type*} (p : Perm P) (x : P) : p.SameCycle x (p x) :=
  p.sameCycle_apply_right.mpr (Perm.SameCycle.refl p x)

private theorem splice_tracks_old_cycle [Finite D]
    (p : Perm D) {a b x y : D} (hab : a ≠ b)
    (hₐ : p.SameCycle x a → a = x) (hᵦ : p.SameCycle x b → b = x)
    (hxy : p.SameCycle x y) :
    (slitBoundaryCycleSplice p a b).SameCycle (Sum.inl x) (Sum.inl y) := by
  classical
  let q := slitBoundaryCycleSplice p a b
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => simpa only [pow_zero, Perm.one_apply] using (Perm.SameCycle.refl q (Sum.inl x))
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    let v := (p ^ n) x
    have hxv : p.SameCycle x (p v) :=
      p.sameCycle_apply_right.mpr (p.sameCycle_pow_right.mpr (Perm.SameCycle.refl p x))
    change q.SameCycle (Sum.inl x) (Sum.inl (p v))
    by_cases hva : p v = a
    · rw [hva, hₐ (hva ▸ hxv)]
    by_cases hvb : p v = b
    · rw [hvb, hᵦ (hvb ▸ hxv)]
    have hq : q (Sum.inl v) = Sum.inl (p v) := by
      rw [slitBoundaryCycleSplice_old p hab, ite_eq_right hva, ite_eq_right hvb]
    exact ih.trans (hq ▸ sameCycle_step q (Sum.inl v))

private theorem splice_merge_old_cycles [Finite D] (p : Perm D) {a b : D}
    (hab : ¬p.SameCycle a b) :
    (slitBoundaryCycleSplice p a b).SameCycle (Sum.inl a) (Sum.inl b) := by
  classical
  let q := slitBoundaryCycleSplice p a b
  have hne : a ≠ b := fun h ↦ hab (h ▸ Perm.SameCycle.refl p a)
  have hPast : p.SameCycle a (p.symm a) :=
    p.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl p a)
  have hReach := splice_tracks_old_cycle p hne (x := a) (fun _ ↦ rfl) (fun h ↦ (hab h).elim) hPast
  have hOld : q (Sum.inl (p.symm a)) = Sum.inr false := by
    rw [slitBoundaryCycleSplice_old p hne, p.apply_symm_apply, ite_eq_left rfl]
  have hNew : q (Sum.inr false) = Sum.inl b := slitBoundaryCycleSplice_false p a b
  exact hReach.trans ((hOld ▸ sameCycle_step q (Sum.inl (p.symm a))).trans
    (hNew ▸ sameCycle_step q (Sum.inr false)))

/-- The splice identifies exactly the two selected old cycles. Each new
shore is in that merged cycle, and all other old cycles are unchanged. -/
public theorem slitBoundaryCycleSplice_sameCycle_iff [Finite D] (p : Perm D) {a b : D}
    (hab : ¬p.SameCycle a b) (z w : D ⊕ Bool) :
    (slitBoundaryCycleSplice p a b).SameCycle z w ↔
      p.SameCycle (slitBoundarySpliceAnchor a z) (slitBoundarySpliceAnchor a w) ∨
      ((p.SameCycle (slitBoundarySpliceAnchor a z) a ∨ p.SameCycle (slitBoundarySpliceAnchor a z) b) ∧
        (p.SameCycle (slitBoundarySpliceAnchor a w) a ∨ p.SameCycle (slitBoundarySpliceAnchor a w) b)) := by
  let q := slitBoundaryCycleSplice p a b
  have hne : a ≠ b := fun h ↦ hab (h ▸ Perm.SameCycle.refl p a)
  constructor
  · intro h
    apply (spliceCode_eq_iff p (a := a) (b := b) z w).mp
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (spliceCode_successor p hab ((q ^ n) z)).symm
  · intro h
    have hMerge := splice_merge_old_cycles p hab
    have hAnchor (x : D ⊕ Bool) : q.SameCycle x (Sum.inl (slitBoundarySpliceAnchor a x)) := by
      cases x with
      | inl x => exact Perm.SameCycle.refl q _
      | inr s =>
        cases s
        · exact ((slitBoundaryCycleSplice_false p a b) ▸ sameCycle_step q (Sum.inr false)).trans hMerge.symm
        · exact (slitBoundaryCycleSplice_true p hne) ▸ sameCycle_step q (Sum.inr true)
    have hAffected (x : D) (hx : p.SameCycle x a ∨ p.SameCycle x b) :
        q.SameCycle (Sum.inl a) (Sum.inl x) := by
      rcases hx with hx | hx
      · exact splice_tracks_old_cycle p hne (fun _ ↦ rfl) (fun h ↦ (hab h).elim) hx.symm
      · exact hMerge.trans (splice_tracks_old_cycle p hne (fun h ↦ (hab h.symm).elim)
          (fun _ ↦ rfl) hx.symm)
    apply (hAnchor z).trans ((?_ : q.SameCycle (Sum.inl (slitBoundarySpliceAnchor a z))
      (Sum.inl (slitBoundarySpliceAnchor a w))).trans (hAnchor w).symm)
    rcases h with h | ⟨hz, hw⟩
    · by_cases hz : p.SameCycle (slitBoundarySpliceAnchor a z) a ∨ p.SameCycle (slitBoundarySpliceAnchor a z) b
      · have hw := hz.elim (fun h' ↦ Or.inl (h.symm.trans h')) (fun h' ↦ Or.inr (h.symm.trans h'))
        exact (hAffected _ hz).symm.trans (hAffected _ hw)
      · exact splice_tracks_old_cycle p hne (fun h' ↦ (hz (Or.inl h')).elim)
          (fun h' ↦ (hz (Or.inr h')).elim) h
    · exact (hAffected _ hz).symm.trans (hAffected _ hw)

/-- The cycle set after the splice is naturally the old cycle set with the
second selected cycle removed. The merged cycle carries the first label. -/
public noncomputable def slitBoundaryCycleSplice_orbitsEquiv [Finite D]
    (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b) :
    EdgeSideOrbit (slitBoundaryCycleSplice p a b) ≃
      {c : EdgeSideOrbit p // c ≠ edgeSideOrbitOf p b} := by
  classical
  let q := slitBoundaryCycleSplice p a b
  have hne : edgeSideOrbitOf p a ≠ edgeSideOrbitOf p b := fun h ↦ hab (Quotient.exact h)
  have hCode (z : D ⊕ Bool) : spliceCode p a b z ≠ edgeSideOrbitOf p b := by
    dsimp only [spliceCode]
    split_ifs with h
    · exact hne
    · exact h
  have hEq (z w : D ⊕ Bool) :
      spliceCode p a b z = spliceCode p a b w ↔ q.SameCycle z w :=
    (spliceCode_eq_iff p (a := a) (b := b) z w).trans (slitBoundaryCycleSplice_sameCycle_iff p hab z w).symm
  let f : EdgeSideOrbit q → {c : EdgeSideOrbit p // c ≠ edgeSideOrbitOf p b} :=
    Quotient.lift (fun z ↦ ⟨spliceCode p a b z, hCode z⟩)
      (fun z w h ↦ Subtype.ext ((hEq z w).mpr h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro c c' h
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c'
    apply Quotient.sound
    exact (hEq z w).mp (congrArg Subtype.val h)
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    refine ⟨edgeSideOrbitOf q (Sum.inl x), Subtype.ext ?_⟩
    change spliceCode p a b (Sum.inl x) = edgeSideOrbitOf p x
    exact ite_eq_right hc

/-- Adding the two shore intervals and joining two distinct cycles reduces
the number of boundary cycles by exactly one. -/
public theorem slitBoundaryCycleSplice_card_orbits_add_one [Finite D]
    (p : Perm D) {a b : D} (hab : ¬p.SameCycle a b) :
    Nat.card (EdgeSideOrbit (slitBoundaryCycleSplice p a b)) + 1 = Nat.card (EdgeSideOrbit p) := by
  classical
  let c := edgeSideOrbitOf p b
  let : Finite (EdgeSideOrbit p) := finite_edgeSideOrbit p
  let : Fintype (EdgeSideOrbit p) := Fintype.ofFinite _
  let : Fintype {x : EdgeSideOrbit p // x = c} := Fintype.ofFinite _
  let : Fintype {x : EdgeSideOrbit p // x ≠ c} := Fintype.ofFinite _
  have hPos : 0 < Fintype.card (EdgeSideOrbit p) := Fintype.card_pos_iff.mpr ⟨c⟩
  rw [Nat.card_congr (slitBoundaryCycleSplice_orbitsEquiv p hab), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x ↦ x = c), Fintype.card_subtype_eq c]
  omega

end LeanGeometry.Ilmanen1995
