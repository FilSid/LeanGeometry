module

public import LeanGeometry.Ilmanen1995.PolygonChordRefinement

/-! # Cyclic successor of an ordered chord subdivision -/

namespace LeanGeometry.Ilmanen1995

open AffineMap

private def refinedChordNext {J : Type*} (σ : Equiv.Perm J)
    (n : J → ℕ) (hn : ∀ i, 0 < n i) (a : Σ i, Fin (n i)) : Σ i, Fin (n i) :=
  if h : a.2.val + 1 < n a.1 then ⟨a.1,⟨a.2.val+1,h⟩⟩
  else ⟨σ a.1,⟨0,hn (σ a.1)⟩⟩

private def refinedChordPrev {J : Type*} (σ : Equiv.Perm J)
    (n : J → ℕ) (hn : ∀ i, 0 < n i) (a : Σ i, Fin (n i)) : Σ i, Fin (n i) :=
  if h : a.2.val = 0 then
    ⟨σ.symm a.1,⟨n (σ.symm a.1)-1, by have := hn (σ.symm a.1); omega⟩⟩
  else
    ⟨a.1,⟨a.2.val-1, by have := a.2.isLt; omega⟩⟩

/-- The true cyclic successor on the refined chords. It increments
within one original edge and moves to the first refinement of the
next original edge precisely at the original polygon vertex. -/
public def refinedChordSuccessor {J : Type*} (σ : Equiv.Perm J)
    (n : J → ℕ) (hn : ∀ i, 0 < n i) : Equiv.Perm (Σ i, Fin (n i)) where
  toFun := refinedChordNext σ n hn
  invFun := refinedChordPrev σ n hn
  left_inv := by
    rintro ⟨i,j⟩
    by_cases h : j.val+1 < n i
    · rw [refinedChordNext,dite_eq_left h,refinedChordPrev]
      have hz : ¬ j.val+1 = 0 := by omega
      rw [dite_eq_right hz]
      exact congrArg (Sigma.mk i) (Fin.ext (by change j.val+1-1 = j.val; omega))
    · rw [refinedChordNext,dite_eq_right h,refinedChordPrev,dite_eq_left rfl]
      have hp : n i-1 = j.val := by have := j.isLt; omega
      exact Sigma.ext (σ.symm_apply_apply i)
        ((Fin.heq_ext_iff (congrArg n (σ.symm_apply_apply i))).mpr
          (by simpa only [σ.symm_apply_apply] using hp))
  right_inv := by
    rintro ⟨i,j⟩
    by_cases h : j.val = 0
    · rw [refinedChordPrev,dite_eq_left h,refinedChordNext]
      have hh : ¬ n (σ.symm i)-1+1 < n (σ.symm i) := by have := hn (σ.symm i); omega
      rw [dite_eq_right hh]
      exact Sigma.ext (σ.apply_symm_apply i)
        ((Fin.heq_ext_iff (congrArg n (σ.apply_symm_apply i))).mpr h.symm)
    · rw [refinedChordPrev,dite_eq_right h,refinedChordNext]
      have hh : j.val-1+1 < n i := by have := j.isLt; omega
      rw [dite_eq_left hh]
      exact congrArg (Sigma.mk i) (Fin.ext (by change j.val-1+1 = j.val; omega))

/-- Explicit successor at all ranks, including the wrap between
original edges. -/
public theorem refinedChordSuccessor_apply {J : Type*} (σ : Equiv.Perm J)
    (n : J → ℕ) (hn : ∀ i, 0 < n i) (i : J) (j : Fin (n i)) :
    refinedChordSuccessor σ n hn ⟨i,j⟩ =
      if h : j.val+1 < n i then ⟨i,⟨j.val+1,h⟩⟩ else ⟨σ i,⟨0,hn (σ i)⟩⟩ := by
  rfl

/-- The terminal refined chord endpoint is precisely the initial
point of its successor as a material point. This includes the last
and first original chords of the closed periodic polygon. -/
public theorem refinedChordSuccessor_endpoints
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm J) (v : J → E) (n : J → ℕ) (hn : ∀ i, 0 < n i)
    (p : ∀ i, Fin (n i+1) → ℝ) (hp₀ : ∀ i, p i 0 = 0)
    (hp₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let left (a : Σ i, Fin (n i)) := lineMap (v a.1) (v (σ a.1)) (p a.1 a.2.castSucc)
    let right (a : Σ i, Fin (n i)) := lineMap (v a.1) (v (σ a.1)) (p a.1 a.2.succ)
    ∀ a, right a = left (refinedChordSuccessor σ n hn a) := by
  rintro left right ⟨i,j⟩
  rw [refinedChordSuccessor_apply]
  by_cases h : j.val+1 < n i
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    have hLast : j.succ = Fin.last (n i) := Fin.ext (by have := j.isLt; simp; omega)
    dsimp [left,right]
    rw [hLast,hp₁,hp₀,lineMap_apply_one,lineMap_apply_zero]

/-- Subdivision never creates a fixed point or a two-cycle when the
original cyclic order had neither. -/
public theorem refinedChordSuccessor_no_short_cycle {J : Type*} (σ : Equiv.Perm J)
    (n : J → ℕ) (hn : ∀ i, 0 < n i)
    (hσ : ∀ i, σ i ≠ i ∧ σ (σ i) ≠ i) (a : Σ i, Fin (n i)) :
    let next := refinedChordSuccessor σ n hn
    next a ≠ a ∧ next (next a) ≠ a := by
  rcases a with ⟨i,j⟩
  intro next
  have h₁ : next ⟨i,j⟩ = if h : j.val+1 < n i then ⟨i,⟨j.val+1,h⟩⟩
      else ⟨σ i,⟨0,hn (σ i)⟩⟩ := refinedChordSuccessor_apply σ n hn i j
  let key := fun z : (Σ i, Fin (n i)) ↦ z.2.val
  let first := fun z : (Σ i, Fin (n i)) ↦ z.1
  by_cases h : j.val+1 < n i
  · rw [dite_eq_left h] at h₁
    refine ⟨?_,?_⟩
    · rw [h₁]
      intro he
      have hv := congrArg key he
      dsimp only [key] at hv
      omega
    · rw [h₁]
      have h₂ : next ⟨i,⟨j.val+1,h⟩⟩ = if hh : j.val+1+1 < n i
          then ⟨i,⟨j.val+1+1,hh⟩⟩ else ⟨σ i,⟨0,hn (σ i)⟩⟩ :=
        refinedChordSuccessor_apply σ n hn _ _
      rw [h₂]
      by_cases hh : j.val+1+1 < n i
      · rw [dite_eq_left hh]
        intro he
        have hv := congrArg key he
        dsimp only [key] at hv
        omega
      · rw [dite_eq_right hh]
        exact fun he ↦ (hσ i).1 (by simpa only [first] using congrArg first he)
  · rw [dite_eq_right h] at h₁
    refine ⟨?_,?_⟩
    · rw [h₁]
      exact fun he ↦ (hσ i).1 (by simpa only [first] using congrArg first he)
    · rw [h₁]
      have h₂ : next ⟨σ i,⟨0,hn (σ i)⟩⟩ = if hh : 0+1 < n (σ i)
          then ⟨σ i,⟨0+1,hh⟩⟩ else ⟨σ (σ i),⟨0,hn (σ (σ i))⟩⟩ :=
        refinedChordSuccessor_apply σ n hn _ _
      rw [h₂]
      by_cases hh : 0+1 < n (σ i)
      · rw [dite_eq_left hh]
        exact fun he ↦ (hσ i).1 (by simpa only [first] using congrArg first he)
      · rw [dite_eq_right hh]
        exact fun he ↦ (hσ i).2 (by simpa only [first] using congrArg first he)

/-- The refined boundary successor of a polygon, including the
last-to-first transition of its actual `ZMod` indices. -/
public def polygonRefinedChordSuccessor {m : ℕ} (n : ZMod (m+3) → ℕ)
    (hn : ∀ i, 0 < n i) : Equiv.Perm (Σ i, Fin (n i)) :=
  let σ : Equiv.Perm (ZMod (m+3)) :=
    { toFun := fun i ↦ i+1
      invFun := fun i ↦ i-1
      left_inv := fun i ↦ add_sub_cancel_right i 1
      right_inv := fun i ↦ sub_add_cancel i 1 }
  refinedChordSuccessor σ n hn

/-- The polygon successor has no short cycles and pairs actual affine
endpoints, including the common material point at the period seam. -/
public theorem polygonRefinedChordSuccessor_geometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : ZMod (m+3) → E) (n : ZMod (m+3) → ℕ) (hn : ∀ i, 0 < n i)
    (p : ∀ i, Fin (n i+1) → ℝ) (hp₀ : ∀ i, p i 0 = 0)
    (hp₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let left (a : Σ i, Fin (n i)) := lineMap (v a.1) (v (a.1+1)) (p a.1 a.2.castSucc)
    let right (a : Σ i, Fin (n i)) := lineMap (v a.1) (v (a.1+1)) (p a.1 a.2.succ)
    let next := polygonRefinedChordSuccessor n hn
    (∀ a, right a = left (next a)) ∧ ∀ a, next a ≠ a ∧ next (next a) ≠ a := by
  intro left right next
  let σ : Equiv.Perm (ZMod (m+3)) :=
    { toFun := fun i ↦ i+1
      invFun := fun i ↦ i-1
      left_inv := fun i ↦ add_sub_cancel_right i 1
      right_inv := fun i ↦ sub_add_cancel i 1 }
  have hσ : ∀ i, σ i ≠ i ∧ σ (σ i) ≠ i := by
    intro i
    constructor
    · change i+1 ≠ i
      intro he
      have h1 : (1 : ZMod (m+3)) = 0 := add_left_cancel (he.trans (add_zero i).symm)
      have hm := ZMod.one_eq_zero_iff.mp h1
      omega
    · change i+1+1 ≠ i
      intro he
      rw [add_assoc,one_add_one_eq_two] at he
      have h2 : (2 : ZMod (m+3)) = 0 := add_left_cancel (he.trans (add_zero i).symm)
      have hd : m+3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (m+3)).mp (by exact_mod_cast h2)
      have hm := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
  exact ⟨refinedChordSuccessor_endpoints σ v n hn p hp₀ hp₁,
    refinedChordSuccessor_no_short_cycle σ n hn hσ⟩

end LeanGeometry.Ilmanen1995
