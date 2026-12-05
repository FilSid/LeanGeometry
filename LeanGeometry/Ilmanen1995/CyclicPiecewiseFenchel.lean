module

public import LeanGeometry.Ilmanen1995.PiecewiseFenchel
public import LeanGeometry.Ilmanen1995.FiniteBoundarySeams
import all LeanGeometry.Ilmanen1995.FiniteBoundarySeams
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total curvature of a cyclically joined family of regular pieces -/

namespace LeanGeometry.Ilmanen1995

open Function Set Filter MeasureTheory
open scoped ContDiff Topology

local notation "J" => Icc (0 : ℝ) 1
local notation "K" => Ioo (0 : ℝ) 1

/-- Matching endpoint values give a continuous cyclic concatenation with
literal parameter readout on every original closed unit interval. -/
public theorem exists_continuous_integerSlab_concat {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) (A : Fin n → ℝ → X) (hC : ∀ i, ContinuousOn (A i) J)
    (hJoin : ∀ i j, finiteBoundaryAfter i j → A i 1 = A j 0) :
    ∃ B : ℝ → X, ContinuousOn B (Icc (0 : ℝ) n) ∧ B n = B 0 ∧
      ∀ i (t : ℝ), t ∈ J → B ((i.val : ℝ)+t) = A i t := by
  classical
  let first : Fin n := ⟨0,hn⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have hLast : last.val+1 = n := by dsimp [last]; omega
  have hLastR : (last.val : ℝ)+1 = n := by exact_mod_cast hLast
  have hCover : ∀ x ∈ Icc (0 : ℝ) n, ∃ i : Fin n, x ∈ boundarySlab i := by
    intro x hx
    rwa [← boundarySlabs_cover hn,mem_iUnion] at hx
  let B (x : ℝ) : X := if hx : x ∈ Icc (0 : ℝ) n then
    let i := (hCover x hx).choose
    A i (boundarySlabParam i (hCover x hx).choose_spec).val
    else A first 0
  have hAgree (i j : Fin n) {t : ℝ} (hi : t ∈ boundarySlab i) (hj : t ∈ boundarySlab j) :
      A i (boundarySlabParam i hi).val = A j (boundarySlabParam j hj).val := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · obtain ⟨hij,hi1,hj0⟩ := boundarySlab_overlap hi hj h
      rw [hi1,hj0]
      exact hJoin i j (Or.inl hij)
    · have hij : i = j := Fin.ext h
      subst j
      rfl
    · obtain ⟨hji,hj1,hi0⟩ := boundarySlab_overlap hj hi h
      rw [hi0,hj1]
      exact (hJoin j i (Or.inl hji)).symm
  have hRead (i : Fin n) {t : ℝ} (ht : t ∈ boundarySlab i) :
      B t = A i (t-i.val) := by
    dsimp only [B]
    rw [dite_eq_left (boundarySlab_subset i ht)]
    exact hAgree _ i _ ht
  have hBC : ContinuousOn B (Icc (0 : ℝ) n) := by
    rw [← boundarySlabs_cover hn]
    apply (locallyFinite_of_finite boundarySlab).continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    intro i
    refine ((hC i).comp (continuousOn_id.sub continuousOn_const) (fun t ht ↦
      (boundarySlabParam i ht).property)).congr (fun t ht ↦ hRead i ht)
  have hParam (i : Fin n) (t : ℝ) (ht : t ∈ J) : B ((i.val : ℝ)+t) = A i t := by
    rw [hRead i ((show (i.val : ℝ)+t ∈ boundarySlab i from
      ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩)),add_sub_cancel_left]
  have hFirst : B 0 = A first 0 := by simpa [first] using hParam first 0 (by simp)
  have hEnd : B n = A last 1 := by simpa only [hLastR] using hParam last 1 (by simp)
  exact ⟨B,hBC,hEnd.trans ((hJoin last first (Or.inr ⟨hLast,rfl⟩)).trans hFirst.symm),hParam⟩

private theorem finiteBoundaryAfter_rotate {n : ℕ} (i : Fin n) :
    finiteBoundaryAfter i (finRotate n i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [finiteBoundaryAfter,coe_finRotate]
    split
    · expose_names
      subst i
      exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl rfl

private theorem openIntegerSlab_unique {n : ℕ} {i j : Fin n} {x : ℝ}
    (hi : x ∈ Ioo (i.val : ℝ) ((i.val : ℝ)+1))
    (hj : x ∈ Ioo (j.val : ℝ) ((j.val : ℝ)+1)) : i = j := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hN : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith [hi.2,hj.1]
  · exact Fin.ext h
  · have hN : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith [hj.2,hi.1]

private theorem intervalIntegrable_from_integerSlabs {X : Type*} [NormedAddCommGroup X]
    {g : ℝ → X} {n : ℕ}
    (h : ∀ i : Fin n, IntervalIntegrable g volume (i.val : ℝ) ((i.val : ℝ)+1)) :
    IntervalIntegrable g volume 0 n := by
  simpa only [Nat.cast_zero] using
    (IntervalIntegrable.trans_iterate (a := fun k : ℕ ↦ (k : ℝ)) (n := n)
      fun k hk ↦ by simpa only [Nat.cast_add,Nat.cast_one] using h ⟨k,hk⟩)

private theorem integral_eq_sum_integerSlabs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} {n : ℕ}
    (h : ∀ i : Fin n, IntervalIntegrable g volume (i.val : ℝ) ((i.val : ℝ)+1)) :
    (∫ x in (0 : ℝ)..n, g x) = ∑ i : Fin n, ∫ x in (i.val : ℝ)..((i.val : ℝ)+1), g x := by
  have hSum := (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ)) (n := n)
    fun k hk ↦ by simpa only [Nat.cast_add,Nat.cast_one] using h ⟨k,hk⟩).symm
  calc
    _ = ∑ k ∈ Finset.range n, ∫ x in (k : ℝ)..((k : ℝ)+1), g x := by
      simpa only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] using hSum
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ x in (k : ℝ)..((k : ℝ)+1), g x) n).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 650000 in
/-- Fenchel's bound for a closed curve given by finitely many actual,
regular `C²` pieces whose oriented unit tangents match at every join.
The integral on each piece uses its true speed and curvature vector. -/
public theorem fenchel_sum_cyclic_piecewise_curvatureVector {n : ℕ} (hn : 0 < n)
    (γ : Fin n → ℝ → E) (hγ : ∀ i t, t ∈ J → ContDiffAt ℝ 2 (γ i) t)
    (hReg : ∀ i t, t ∈ J → deriv (γ i) t ≠ 0)
    (hPosition : ∀ i j, finiteBoundaryAfter i j → γ i 1 = γ j 0)
    (hJoin : ∀ i j, finiteBoundaryAfter i j →
      NormedSpace.normalize (deriv (γ i) 1) = NormedSpace.normalize (deriv (γ j) 0)) :
    2 * Real.pi ≤ ∑ i : Fin n, ∫ t in (0 : ℝ)..1,
      ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖ := by
  classical
  let A (i : Fin n) (t : ℝ) := NormedSpace.normalize (deriv (γ i) t)
  have hDer (i : Fin n) (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (deriv (γ i)) t :=
    (hγ i t ht).derivWithin (by decide)
  have hAC (i : Fin n) (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (A i) t :=
    (((hDer i t ht).norm ℝ (hReg i t ht)).inv (norm_ne_zero_iff.mpr (hReg i t ht))).smul (hDer i t ht)
  obtain ⟨T,hTC,hClosed,hRead⟩ := exists_continuous_integerSlab_concat hn A
    (fun i t ht ↦ (hAC i t ht).continuousAt.continuousWithinAt) hJoin
  let slab (i : Fin n) : Set ℝ := Ioo (i.val : ℝ) ((i.val : ℝ)+1)
  let marks : Finset ℝ := Finset.univ.image (fun i : Fin (n+1) ↦ (i.val : ℝ))
  have hSlab (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) : ∃ i : Fin n, t ∈ boundarySlab i :=
    mem_iUnion.mp (boundarySlabs_cover hn ▸ ht)
  have hOpen (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) (hm : t ∉ marks) : ∃ i, t ∈ slab i := by
    obtain ⟨i,hi⟩ := hSlab t ht
    refine ⟨i,lt_of_le_of_ne hi.1 ?_,lt_of_le_of_ne hi.2 ?_⟩
    · intro he
      exact hm (Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,he⟩)
    · intro he
      exact hm (Finset.mem_image.mpr ⟨i.succ,Finset.mem_univ _,by simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one] using he.symm⟩)
  have hParam (i : Fin n) {t : ℝ} (ht : t ∈ boundarySlab i) : t-i.val ∈ J :=
    (boundarySlabParam i ht).property
  have hAt (i : Fin n) {t : ℝ} (ht : t ∈ boundarySlab i) : T t = A i (t-i.val) := by
    have h := hRead i (t-i.val) (hParam i ht)
    rwa [add_sub_cancel] at h
  have hUnit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) : ‖T t‖ = 1 := by
    obtain ⟨i,hi⟩ := hSlab t ht
    rw [hAt i hi]
    exact NormedSpace.norm_normalize (hReg i _ (hParam i hi))
  have hD (i : Fin n) (t : ℝ) (ht : t ∈ slab i) :
      HasDerivAt T (deriv (A i) (t-i.val)) t := by
    have hD₀ := (hAC i _ (hParam i (Ioo_subset_Icc_self ht))).differentiableAt (by decide)
    have hNear : ∀ᶠ x in 𝓝 t, x ∈ slab i := Ioo_mem_nhds ht.1 ht.2
    exact (hD₀.hasDerivAt.comp_sub_const t i.val).congr_of_eventuallyEq
      (hNear.mono fun x hx ↦ hAt i (Ioo_subset_Icc_self hx))
  have hV (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) n) (hm : t ∉ marks) : HasDerivAt T (deriv T t) t := by
    obtain ⟨i,hi⟩ := hOpen t (Ioo_subset_Icc_self ht) hm
    rw [(hD i t hi).deriv]
    exact hD i t hi
  let speed (t : ℝ) : ℝ := if ht : ∃ i, t ∈ slab i then
    ‖deriv (γ ht.choose) (t-ht.choose.val)‖ else 1
  have hSpeedRead (i : Fin n) {t : ℝ} (ht : t ∈ slab i) : speed t = ‖deriv (γ i) (t-i.val)‖ := by
    let h : ∃ j, t ∈ slab j := ⟨i,ht⟩
    change (if h' : ∃ j, t ∈ slab j then ‖deriv (γ h'.choose) (t-h'.choose.val)‖ else 1) = _
    rw [dite_eq_left h,openIntegerSlab_unique h.choose_spec ht]
  have hSpeedPos (t : ℝ) : 0 < speed t := by
    by_cases ht : ∃ i, t ∈ slab i
    · obtain ⟨i,hi⟩ := ht
      rw [hSpeedRead i hi]
      exact norm_pos_iff.mpr (hReg i _ (hParam i (Ioo_subset_Icc_self hi)))
    · simp only [speed,dite_eq_right ht,zero_lt_one]
  have hSpeedLocal (i : Fin n) : IntervalIntegrable speed volume i.val ((i.val : ℝ)+1) := by
    have hC : ContinuousOn (fun t : ℝ ↦ ‖deriv (γ i) (t-i.val)‖) (boundarySlab i) :=
      fun t ht ↦ by
        have hShift : ContinuousAt (fun s : ℝ ↦ s-(i.val : ℝ)) t :=
          (continuous_id.sub continuous_const).continuousAt
        exact ((hDer i _ (hParam i ht)).continuousAt.norm.comp (f := fun s : ℝ ↦ s-(i.val : ℝ)) (x := t) hShift).continuousWithinAt
    refine (hC.intervalIntegrable_of_Icc (by linarith)).congr_uIoo ?_
    rw [uIoo_of_le (by linarith : (i.val : ℝ) ≤ (i.val : ℝ)+1)]
    exact fun t ht ↦ (hSpeedRead i ht).symm
  have hVLocal (i : Fin n) : IntervalIntegrable (fun t ↦ ‖deriv T t‖) volume i.val ((i.val : ℝ)+1) := by
    have hC : ContinuousOn (fun t : ℝ ↦ ‖deriv (A i) (t-i.val)‖) (boundarySlab i) :=
      fun t ht ↦ by
        have hShift : ContinuousAt (fun s : ℝ ↦ s-(i.val : ℝ)) t :=
          (continuous_id.sub continuous_const).continuousAt
        exact (((hAC i _ (hParam i ht)).derivWithin (m := 0) (by decide)).continuousAt.norm.comp (f := fun s : ℝ ↦ s-(i.val : ℝ))
          (x := t) hShift).continuousWithinAt
    refine (hC.intervalIntegrable_of_Icc (by linarith)).congr_uIoo ?_
    rw [uIoo_of_le (by linarith : (i.val : ℝ) ≤ (i.val : ℝ)+1)]
    exact fun t ht ↦ congrArg norm (hD i t ht).deriv.symm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hW := (intervalIntegrable_from_integerSlabs hSpeedLocal).smul_continuousOn
    (by rwa [uIcc_of_le hnR.le])
  have hFTC (i : Fin n) : (∫ t in (i.val : ℝ)..((i.val : ℝ)+1), speed t • T t) = γ i 1 - γ i 0 := by
    calc
      (∫ t in (i.val : ℝ)..((i.val : ℝ)+1), speed t • T t) =
          ∫ t in (i.val : ℝ)..((i.val : ℝ)+1), deriv (γ i) (t-i.val) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro t ht
        change speed t • T t = deriv (γ i) (t-i.val)
        rw [hSpeedRead i ht,hAt i (Ioo_subset_Icc_self ht)]
        exact NormedSpace.norm_smul_normalize _
      _ = ∫ t in (0 : ℝ)..1, deriv (γ i) t := by
        rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left]
      _ = γ i 1 - γ i 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht ↦ (hγ i t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ ((hγ i t (Ioo_subset_Icc_self ht)).differentiableAt (by decide)).hasDerivAt)
        ((show ContinuousOn (deriv (γ i)) J from fun t ht ↦
          (hDer i t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc zero_le_one)
  have hMean : (∫ t in (0 : ℝ)..n, speed t • T t) = 0 := by
    rw [integral_eq_sum_integerSlabs (fun i ↦ hW.mono_set (by
      rw [uIcc_of_le hnR.le,uIcc_of_le (by linarith)]
      exact boundarySlab_subset i))]
    simp_rw [hFTC,hPosition _ _ (finiteBoundaryAfter_rotate _)]
    rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate n) (fun i ↦ γ i 0),sub_self]
  have hEstimate := two_pi_le_integral_norm_deriv_of_piecewise_closed_unit_path hnR marks hTC
    hUnit hV (intervalIntegrable_from_integerSlabs hVLocal) hClosed
    (intervalIntegrable_from_integerSlabs hSpeedLocal) (fun t _ ↦ hSpeedPos t) hMean
  refine hEstimate.trans_eq ?_
  rw [integral_eq_sum_integerSlabs hVLocal]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∫ t in (i.val : ℝ)..((i.val : ℝ)+1), ‖deriv T t‖) =
        ∫ t in (i.val : ℝ)..((i.val : ℝ)+1), ‖deriv (A i) (t-i.val)‖ := by
      exact intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        (fun t ht ↦ congrArg norm (hD i t ht).deriv)
    _ = ∫ t in (0 : ℝ)..1, ‖deriv (A i) t‖ := by
      rw [intervalIntegral.integral_comp_sub_right (fun u ↦ ‖deriv (A i) u‖),sub_self,add_sub_cancel_left]
    _ = ∫ t in (0 : ℝ)..1, ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖ :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t ht ↦
        (norm_curveCurvatureVector_mul_speed (γ i) (hReg i t (Ioo_subset_Icc_self ht))).symm)

end LeanGeometry.Ilmanen1995
