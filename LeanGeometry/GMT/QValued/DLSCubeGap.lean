module

public import LeanGeometry.GMT.QValued.DLSCubeMean
import Mathlib.Algebra.Order.Group.MinMax

/-! # Selecting gaps among the pairwise sheet distances

At least one of Q²+1 separated radii avoids all Q² distances. Assign
continuous scores to the usable radii so that a hard cutoff at a single
radius is stable on the support of that score.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E]
  {I : Type*} [Fintype I] {Q : ℕ} {r s D R : ℝ}
variable [NeZero Q]
local notation "J" => Fin (Q*Q+1)

@[expose] def dlsGapScale {Q : ℕ} (k : Fin (Q*Q+1)) : ℝ := 100 * ((k.val:ℝ)+1)
@[expose] def dlsGapBound (Q : ℕ) : ℝ := 100 * (((Q*Q:ℕ):ℝ)+1)

omit [NeZero Q] in
theorem dlsGapScale_bounds (k : J) : 100 ≤ dlsGapScale k ∧ dlsGapScale k ≤ dlsGapBound Q := by
  have h : (k.val:ℝ) ≤ (↑(Q*Q:ℕ):ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  unfold dlsGapScale dlsGapBound
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k.val]

private def margin (T : Sym E Q) (r : ℝ) (k : J) (ij : Fin Q × Fin Q) :=
  |dist (sheets T ij.1) (sheets T ij.2) - dlsGapScale k * r|

private def gap (T : Sym E Q) (r : ℝ) (k : J) :=
  margin T r k (Finite.exists_min (margin T r k)).choose

def dlsGapScore (T : Sym E Q) (r : ℝ) (k : J) :=
  max (gap T r k - 30 * r) 0

theorem dlsGapScore_nonneg (T : Sym E Q) (r : ℝ) (k : J) :
    0 ≤ dlsGapScore T r k := le_max_right ..

theorem dlsGapScore_avoids {T : Sym E Q} {k : J} (h : 0 < dlsGapScore T r k) (i j : Fin Q) :
    30*r < |dist (sheets T i) (sheets T j) - dlsGapScale k * r| := by
  have hg : 30*r < gap T r k := sub_pos.mp
    ((lt_max_iff.mp h).resolve_right (lt_irrefl _))
  exact hg.trans_le ((Finite.exists_min (margin T r k)).choose_spec (i,j))

theorem dlsGapScore_sum (hr : 0 < r) (T : Sym E Q) :
    r ≤ ∑ k : J, dlsGapScore T r k := by
  suffices ∃ k : J, 31*r ≤ gap T r k by
    obtain ⟨k,hk⟩ := this
    have hl := Finset.single_le_sum (f:=dlsGapScore T r)
      (fun i _ => dlsGapScore_nonneg T r i) (Finset.mem_univ k)
    exact le_trans (le_max_of_le_left (by linarith)) hl
  by_contra! hn
  let p := fun k : J => (Finite.exists_min (margin T r k)).choose
  have hi : Function.Injective p := by
    intro i j hij
    have ha : margin T r i (p i) < 31*r := hn i
    have hb : margin T r j (p j) < 31*r := hn j
    rw [hij] at ha
    unfold margin dlsGapScale at ha hb
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hb
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have hu : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast h
      nlinarith only [h₁,h₄,h₂,h₃,hr,mul_le_mul_of_nonneg_right hu hr.le]
    · exact h
    have hu : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast h
    nlinarith only [h₁,h₄,h₂,h₃,hr,mul_le_mul_of_nonneg_right hu hr.le]
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin,Fintype.card_prod] at hc
  omega

private theorem gap_le (T S : Sym E Q) (k : J) (h : dist T S ≤ D) (h' : |r-s| ≤ D) :
    gap T r k ≤ gap S s k + (2+dlsGapScale k)*D := by
  obtain ⟨p,hp⟩ := dls_match_sheets S T
  let a := (Finite.exists_min (margin S s k)).choose
  let i := a.1
  let j := a.2
  have hi := (hp i).trans ((dist_comm S T).le.trans h)
  have hj := (hp j).trans ((dist_comm S T).le.trans h)
  have hk : 0 ≤ dlsGapScale k := le_trans (by norm_num) (dlsGapScale_bounds k).1
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp h').1 hk
  have hn := mul_le_mul_of_nonneg_left (abs_le.mp h').2 hk
  refine ((Finite.exists_min (margin T r k)).choose_spec (p i,p j)).trans ?_
  change |dist (sheets T (p i)) (sheets T (p j)) - dlsGapScale k * r| ≤
    |dist (sheets S i) (sheets S j) - dlsGapScale k * s| + _
  have hu := dist_triangle4 (sheets T (p i)) (sheets S i) (sheets S j) (sheets T (p j))
  have hv := dist_triangle4 (sheets S i) (sheets T (p i)) (sheets T (p j)) (sheets S j)
  rw [dist_comm (sheets T (p i)) (sheets S i)] at hu
  rw [dist_comm (sheets T (p j)) (sheets S j)] at hv
  set u := dist (sheets S i) (sheets S j) - dlsGapScale k * s with he
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self u,neg_le_abs u]

theorem dlsGapScore_lip {T S : Sym E Q} (k : J) (h : dist T S ≤ D) (h' : |r-s| ≤ D) :
    |dlsGapScore T r k - dlsGapScore S s k| ≤ (32 + dlsGapBound Q)*D := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have hD := dist_nonneg.trans h
  have hu := gap_le T S k h h'
  have hv := gap_le S T k ((dist_comm ..).le.trans h) ((abs_sub_comm ..).le.trans h')
  have hw := mul_le_mul_of_nonneg_right (dlsGapScale_bounds k).2 hD
  rw [abs_le] at h' ⊢
  constructor <;> linarith

end LeanGeometry.QValued
