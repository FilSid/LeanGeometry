module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # A Lipschitz field of compatible strict inward directions -/

namespace LeanGeometry.Ilmanen1995

open Set Function Metric
open scoped BigOperators NNReal

variable {B E : Type*} [MetricSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lipschitzWith_tent_smul (x : B) (r : ℝ) (v : E) :
    LipschitzWith ‖v‖₊ (fun y : B ↦ max (r - dist y x) 0 • v) := by
  have hTent : LipschitzWith 1 (fun y : B ↦ max (r - dist y x) 0) := by
    simpa using ((LipschitzWith.const (α := B) r).sub (LipschitzWith.dist_left x)).max_const 0
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (hTent.dist_le_mul a b) (norm_nonneg v)

/-- A finite sum of positive metric tent weights gives one globally compatible
Lipschitz direction field whenever each boundary point has a locally available
constant inward direction. The admissible directions at a point need only be
closed under addition and strictly positive scalar multiplication. -/
public theorem exists_lipschitz_inwardDirection_of_local_constants
    [CompactSpace B] (C : B → Set E)
    (hAdd : ∀ x u v, u ∈ C x → v ∈ C x → u + v ∈ C x)
    (hScale : ∀ (x : B) (a : ℝ) (v : E), 0 < a → v ∈ C x → a • v ∈ C x)
    (hLocal : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ v, ∀ y ∈ ball x r, v ∈ C y) :
    ∃ (K : ℝ≥0) (v : B → E), LipschitzWith K v ∧ ∀ x, v x ∈ C x := by
  classical
  choose r hr v hv using hLocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : B ↦ ball x (r x))
    (fun _ ↦ isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (hr x)⟩)
  let w (i x : B) : ℝ := max (r i - dist x i) 0
  let F (T : Finset B) (x : B) : E := ∑ i ∈ T, w i x • v i
  have hLip (T : Finset B) : ∃ K : ℝ≥0, LipschitzWith K (F T) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp [F]⟩
    | @insert i T hi hT =>
      obtain ⟨KT,hKT⟩ := hT
      exact ⟨_, by simpa [F, Finset.sum_insert hi] using
        (lipschitzWith_tent_smul i (r i) (v i)).add hKT⟩
  obtain ⟨K,hK⟩ := hLip s
  refine ⟨K,F s,hK,?_⟩
  intro x
  have hPositive {i : B} : 0 < w i x ↔ x ∈ ball i (r i) := by
    simp [w, mem_ball, sub_pos]
  have hTerm {i : B} (hi : 0 < w i x) : w i x • v i ∈ C x :=
    hScale x _ _ hi (hv i x (hPositive.mp hi))
  have hZero {i : B} (hi : ¬0 < w i x) : w i x • v i = 0 := by
    have hwi : w i x = 0 := le_antisymm (le_of_not_gt hi) (le_max_right _ _)
    simp [hwi]
  have hSum (T : Finset B) : (∃ i ∈ T, 0 < w i x) → F T x ∈ C x := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi hT =>
      intro hAct
      by_cases hiw : 0 < w i x
      · by_cases hTail : ∃ j ∈ T, 0 < w j x
        · simpa only [F, Finset.sum_insert hi] using
            hAdd x _ _ (hTerm hiw) (hT hTail)
        · have hF : F T x = 0 := Finset.sum_eq_zero (fun j hj ↦
            hZero (fun hjw ↦ hTail ⟨j,hj,hjw⟩))
          simpa only [F, Finset.sum_insert hi, ← show F T x = _ from rfl, hF, add_zero]
            using hTerm hiw
      · obtain ⟨j,hj,hjw⟩ := hAct
        have hjT : j ∈ T := (Finset.mem_insert.mp hj).resolve_left (by
          rintro rfl
          exact hiw hjw)
        have hF : F (insert i T) x = w i x • v i + F T x := Finset.sum_insert hi
        rw [hF, hZero hiw, zero_add]
        exact hT ⟨j,hjT,hjw⟩
  apply hSum
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
  exact ⟨i,his,hPositive.mpr hxi⟩

end LeanGeometry.Ilmanen1995
