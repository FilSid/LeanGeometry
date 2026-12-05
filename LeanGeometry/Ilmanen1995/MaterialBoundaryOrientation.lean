module

public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fintype.EquivFin

/-! # Orienting an unsigned pairing of boundary ports

Cross an edge to its other port and then follow the unsigned pairing.
The orbit in the opposite direction is distinct, since a self-reversed
orbit would fix an edge flip or an endpoint pairing. Choosing between
the two opposed orbits keeps one direction of each edge.
-/

namespace LeanGeometry.Ilmanen1995

open Equiv Function

private theorem perm_inv_eq_of_involutive {P : Type*} (R : Perm P) (hR : Involutive R) :
    R⁻¹ = R := by
  ext z
  change R.symm z = R z
  apply R.injective
  rw [R.apply_symm_apply]
  exact (hR z).symm

private theorem involutive_flip_zpow {P : Type*} (A R : Perm P)
    (hA : Involutive A) (hR : Involutive R) (k : ℤ) (z : P) :
    R (((A * R) ^ k) z) = ((A * R) ^ (-k)) (R z) := by
  have hConj : R * (A * R) * R⁻¹ = (A * R)⁻¹ := calc
    _ = R * A := by simp [mul_assoc]
    _ = _ := by rw [mul_inv_rev, perm_inv_eq_of_involutive R hR, perm_inv_eq_of_involutive A hA]
  have hConjPow : R * ((A * R) ^ k) * R⁻¹ = (A * R) ^ (-k) := calc
    _ = (R * (A * R) * R⁻¹) ^ k := conj_zpow.symm
    _ = _ := by rw [hConj, inv_zpow, zpow_neg]
  have hEval := congrArg (fun p : Perm P ↦ p (R z)) hConjPow
  have hInvEval : R⁻¹ (R z) = z := R.symm_apply_apply z
  simpa only [Perm.mul_apply, hInvEval] using hEval

/-- The two directions of a walk obtained from fixed-point-free involutions
lie in distinct successor cycles. It suffices to check each integer exponent
by its parity. -/
public theorem not_sameCycle_flip_of_free_involutions
    {P : Type*} (A R : Perm P) (hA : Involutive A) (hR : Involutive R)
    (hFreeA : ∀ x, A x ≠ x) (hFreeR : ∀ x, R x ≠ x) (x : P) :
    ¬ (A * R).SameCycle x (R x) := by
  rintro ⟨k, hk⟩
  let F := A * R
  let m := k / 2
  have hFR : F * R = A := by
    calc
      (A * R) * R = (A * R) * R⁻¹ :=
        congrArg ((A * R) * ·) (perm_inv_eq_of_involutive R hR).symm
      _ = A := mul_inv_cancel_right A R
  have hFlip (j : ℤ) : R ((F ^ j) x) = (F ^ (-j)) (R x) :=
    involutive_flip_zpow A R hA hR j x
  have hk' : (F ^ k) x = R x := hk
  by_cases hEven : k % 2 = 0
  · have hEq : -m + k = m := by dsimp [m]; omega
    apply hFreeR ((F ^ m) x)
    rw [hFlip, ← hk', ← Perm.mul_apply, ← zpow_add, hEq]
  · have hEq : -(m+1) + k = m := by dsimp [m]; omega
    have hRm : R ((F ^ (m+1)) x) = (F ^ m) x := by
      rw [hFlip, ← hk', ← Perm.mul_apply, ← zpow_add, hEq]
    apply hFreeA ((F ^ (m+1)) x)
    calc
      A ((F ^ (m+1)) x) = (F * R) ((F ^ (m+1)) x) := by rw [hFR]
      _ = F ((F ^ m) x) := by rw [Perm.mul_apply, hRm]
      _ = (F ^ (1+m)) x := by simp only [zpow_add, zpow_one, Perm.mul_apply]
      _ = _ := by rw [add_comm]

/-- An unsigned pairing of the ports of finitely many actual boundary
edges can be oriented consistently. Each edge is used once, and the
two equations read the terminal and initial ports at their true partners. -/
public theorem exists_materialBoundaryOrientation_of_portPairing
    {B : Type*} [Finite B] (pair : B × Bool → B × Bool)
    (hInv : Involutive pair) (hFree : ∀ z, pair z ≠ z) :
    ∃ (start : B → Bool) (next : Perm B),
      (∀ b, pair (b, !start b) = (next b, start (next b))) ∧
      (∀ b, pair (b, start b) = (next.symm b, !start (next.symm b))) := by
  classical
  let A := hInv.toPerm
  let R := slitDartReverse B
  let F := A * R
  have hR : Involutive R := by rintro ⟨b, s⟩; cases s <;> rfl
  have hFreeR (z : B × Bool) : R z ≠ z := by
    rcases z with ⟨b, s⟩
    intro h
    have hs := congrArg Prod.snd h
    change (!s) = s at hs
    cases s <;> simp at hs
  have hOpp (z : B × Bool) : edgeSideOrbitOf F z ≠ edgeSideOrbitOf F (R z) := by
    intro h
    exact not_sameCycle_flip_of_free_involutions A R hInv hR hFree hFreeR z (Quotient.exact h)
  let : Fintype (EdgeSideOrbit F) := Fintype.ofFinite _
  let rank := Fintype.equivFin (EdgeSideOrbit F)
  let lab (z : B × Bool) := rank (edgeSideOrbitOf F z)
  let start (b : B) := decide (lab (b, true) < lab (b, false))
  have hRead (z : B × Bool) : z.2 = start z.1 ↔ lab z < lab (R z) := by
    rcases z with ⟨b, s⟩
    have hne : lab (b, false) ≠ lab (b, true) := fun h ↦ hOpp (b, false) (rank.injective h)
    by_cases hlt : lab (b, false) < lab (b, true)
    · have hnot := not_lt_of_ge hlt.le
      cases s <;> simp [start, R, slitDartReverse, hnot, hlt]
    · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      cases s <;> simp [start, R, slitDartReverse, hlt, hgt]
  have hLabel (z : B × Bool) : lab (F z) = lab z :=
    congrArg rank (edgeSideOrbitOf_successor F z)
  have hReverse (z : B × Bool) : R (F z) = F.symm (R z) := by
    change R (F z) = F⁻¹ (R z)
    simpa only [zpow_one, zpow_neg_one] using involutive_flip_zpow A R hInv hR 1 z
  have hOppLabel (z : B × Bool) : lab (R (F z)) = lab (R z) := by
    rw [hReverse]
    simpa only [F.apply_symm_apply] using (hLabel (F.symm (R z))).symm
  have hSelected (z : B × Bool) : (F z).2 = start (F z).1 ↔ z.2 = start z.1 := by
    rw [hRead, hRead, hLabel, hOppLabel]
  let e : B ≃ {z : B × Bool // z.2 = start z.1} :=
    { toFun := fun b ↦ ⟨(b, start b), rfl⟩
      invFun := fun z ↦ z.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm) }
  let next := (e.trans (F.subtypePerm hSelected)).trans e.symm
  have hNext (b : B) : pair (b, !start b) = (next b, start (next b)) := by
    have h := e.apply_symm_apply (F.subtypePerm hSelected (e b))
    exact (congrArg Subtype.val h).symm
  refine ⟨start, next, hNext, fun b ↦ ?_⟩
  have h := congrArg pair (hNext (next.symm b))
  simpa only [hInv _, next.apply_symm_apply] using h.symm

end LeanGeometry.Ilmanen1995
