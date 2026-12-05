module

public import LeanGeometry.Ilmanen1995.PhysicalInwardDirectionField
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import all LeanGeometry.Ilmanen1995.PhysicalInwardDirectionField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Smooth material direction readouts with finitely many fixed visits -/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Metric Topology
open scoped BigOperators NNReal ContDiff

variable {B P E : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth physical bumps give a field of strict inward directions on
the abstract boundary. The field is locally the pullback of a smooth,
globally Lipschitz function on the physical plane. At a finite set of
prescribed visits, the corresponding locally admissible vectors are
kept constant in neighborhoods of those visits. -/
public theorem exists_inwardDirection_with_prescribed_local_physical_smooth
    (p : B → P) (hp : Continuous p) (C : B → Set E)
    (S : Set B) (hS : S.Finite) (direction : B → E)
    (hAdd : ∀ x u v, u ∈ C x → v ∈ C x → u + v ∈ C x)
    (hScale : ∀ (x : B) (a : ℝ) (v : E), 0 < a → v ∈ C x → a • v ∈ C x)
    (hLocal : ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ InjOn p U ∧
      ∃ v, (x ∈ S → v = direction x) ∧ ∀ y ∈ U, v ∈ C y) :
    ∃ v : B → E, Continuous v ∧ (∀ x, v x ∈ C x) ∧
      (∀ x, ∃ (K : ℝ≥0) (f : P → E), ContDiff ℝ ∞ f ∧
        LipschitzWith K f ∧ v =ᶠ[𝓝 x] f ∘ p) ∧
      ∀ x ∈ S, v =ᶠ[𝓝 x] fun _ ↦ direction x := by
  classical
  choose U hU hU0 hInj a haS ha using hLocal
  let U' (i : B) := U i \ (S \ {i})
  have hU' (i : B) : IsOpen (U' i) := (hU i).sdiff (hS.sdiff.isClosed)
  have hU₀' (i : B) : i ∈ U' i := ⟨hU0 i, by simp⟩
  choose W r hW hW0 hWU hr hFront using
    fun i ↦ exists_physicalTent hp (hU' i) (hU₀' i) ((hInj i).mono sdiff_subset)
  let η (i : B) : ContDiffBump (p i) := ⟨r i/2,r i,half_pos (hr i),half_lt_self (hr i)⟩
  let w (i x : B) : ℝ := if x ∈ W i then η i (p x) else 0
  let N (i : B) := W i ∩ p ⁻¹' ball (p i) (r i)
  have hN (i : B) : IsOpen (N i) := (hW i).inter (isOpen_ball.preimage hp)
  have hN0 (i : B) : i ∈ N i := ⟨hW0 i,mem_ball_self (hr i)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover N hN
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hN0 x⟩)
  let F (T : Finset B) (x : B) : E := ∑ i ∈ T, w i x • a i
  have hZeroNear (i x : B) (hi : x ∉ W i) : (fun y ↦ w i y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    by_cases hc : x ∈ closure (W i)
    · have hf : x ∈ frontier (W i) := ⟨hc,by simpa only [(hW i).interior_eq] using hi⟩
      have hBig : {y : B | r i < dist (p y) (p i)} ∈ 𝓝 x :=
        (isOpen_lt continuous_const ((continuous_id.dist continuous_const).comp hp)).mem_nhds
          (hFront i x hf)
      filter_upwards [hBig] with y hy
      have hy' : η i (p y) = 0 := (η i).zero_of_le_dist (le_of_lt hy)
      simp [w,hy']
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      have hy' : y ∉ W i := fun he ↦ hy (subset_closure he)
      simp [w,hy']
  have hLocalTerm (i x : B) : ∃ f : P → E, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (fun y ↦ w i y • a i) =ᶠ[𝓝 x] f ∘ p := by
    by_cases hi : x ∈ W i
    · let f (y : P) := η i y • a i
      have hSmooth : ContDiff ℝ ∞ f := (η i).contDiff.smul contDiff_const
      have hCompact : HasCompactSupport f :=
        HasCompactSupport.smul_right (f' := fun _ ↦ a i) (η i).hasCompactSupport
      refine ⟨f,hSmooth,hCompact,?_⟩
      filter_upwards [(hW i).mem_nhds hi] with y hy
      simp [w,hy,f]
    · refine ⟨fun _ ↦ 0,contDiff_const,HasCompactSupport.zero,?_⟩
      filter_upwards [hZeroNear i x hi] with y hy
      change w i y = 0 at hy
      simp [hy]
  have hLocalSum (T : Finset B) (x : B) :
      ∃ f : P → E, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ F T =ᶠ[𝓝 x] f ∘ p := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0,contDiff_const,HasCompactSupport.zero,by simp [F,Function.comp_def]⟩
    | @insert i T hi hT =>
      obtain ⟨f,hK,hf₀,hf⟩ := hLocalTerm i x
      obtain ⟨g,hL,hg₀,hg⟩ := hT
      refine ⟨fun u ↦ f u+g u,hK.add hL,hf₀.add hg₀,?_⟩
      filter_upwards [hf,hg] with y hy₁ hy₂
      change w i y • a i = f (p y) at hy₁
      change F T y = g (p y) at hy₂
      change F (insert i T) y = f (p y)+g (p y)
      rw [show F (insert i T) y = w i y • a i + F T y from Finset.sum_insert hi,hy₁,hy₂]
  refine ⟨F s,?_ ,?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨f,hf,_,hEq⟩ := hLocalSum s x
    exact ((hf.continuous.comp hp).continuousAt (x := x)).congr hEq.symm
  · intro x
    have hPositive {i : B} : 0 < w i x ↔ x ∈ N i := by
      by_cases hi : x ∈ W i
      · have hB : 0 < η i (p x) ↔ p x ∈ ball (p i) (r i) := by
          constructor
          · intro h
            have hm : p x ∈ Function.support (η i) := h.ne'
            rw [(η i).support_eq] at hm
            exact hm
          · exact (η i).pos_of_mem_ball
        simpa only [w,ite_eq_left hi,N,mem_inter_iff,hi,true_and,mem_preimage] using hB
      · simp [w,N,hi]
    have hTerm {i : B} (hi : 0 < w i x) : w i x • a i ∈ C x :=
      hScale x _ _ hi (ha i x (hWU i (hPositive.mp hi).1).1)
    have hZero {i : B} (hi : ¬0 < w i x) : w i x • a i = 0 := by
      have hw : 0 ≤ w i x := by
        by_cases h : x ∈ W i
        · simpa only [w,ite_eq_left h] using (η i).nonneg (x := p x)
        · simp [w,h]
      rw [le_antisymm (le_of_not_gt hi) hw,zero_smul]
    have hSum (T : Finset B) : (∃ i ∈ T, 0 < w i x) → F T x ∈ C x := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi hT =>
        intro hAct
        have hF : F (insert i T) x = w i x • a i + F T x := Finset.sum_insert hi
        rw [hF]
        by_cases hwi : 0 < w i x
        · by_cases hTail : ∃ j ∈ T, 0 < w j x
          · exact hAdd x _ _ (hTerm hwi) (hT hTail)
          · have hF₀ : F T x = 0 := Finset.sum_eq_zero (fun j hj ↦
              hZero (fun hjw ↦ hTail ⟨j,hj,hjw⟩))
            rw [hF₀,add_zero]
            exact hTerm hwi
        · obtain ⟨j,hj,hjw⟩ := hAct
          have hjT : j ∈ T := (Finset.mem_insert.mp hj).resolve_left (by
            rintro rfl
            exact hwi hjw)
          rw [hZero hwi,zero_add]
          exact hT ⟨j,hjT,hjw⟩
    apply hSum
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
    exact ⟨i,his,hPositive.mpr hxi⟩
  · intro x
    obtain ⟨f,hf,hf₀,hEq⟩ := hLocalSum s x
    obtain ⟨K,hK⟩ := hf.lipschitzWith_of_hasCompactSupport hf₀ (by simp)
    exact ⟨K,f,hf,hK,hEq⟩
  · intro x hxS
    have hOff (i : B) (hi : i ≠ x) : x ∉ W i :=
      fun h ↦ (hWU i h).2 ⟨hxS,by simpa using hi.symm⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
    have hix : i = x := by by_contra hn; exact hOff i hn hxi.1
    have hx : x ∈ s := hix ▸ his
    have hRest : ∀ᶠ y in 𝓝 x, ∀ j ∈ s.erase x, w j y = 0 := by
      rw [Filter.eventually_all_finset]
      exact fun j hj ↦ hZeroNear j x (hOff j (Finset.mem_erase.mp hj).1)
    have hOwn : ∀ᶠ y in 𝓝 x, (η x) (p y) = 1 :=
      (η x).eventuallyEq_one.comp_tendsto (hp.continuousAt (x := x))
    filter_upwards [hRest,hOwn,(hW x).mem_nhds (hW0 x)] with y hOther hEq hy
    change (∑ j ∈ s, w j y • a j) = direction x
    rw [← Finset.sum_erase_add (f := fun j ↦ w j y • a j) s hx]
    have hOtherSum : (∑ j ∈ s.erase x, w j y • a j) = 0 := by
      exact Finset.sum_eq_zero (fun j hj ↦ by rw [hOther j hj,zero_smul])
    rw [hOtherSum,zero_add,show w x y = 1 from ite_eq_left hy |>.trans hEq,one_smul,haS x hxS]

/-- Smooth material selection in the absence of prescribed visits. -/
public theorem exists_inwardDirection_with_local_physical_smooth
    (p : B → P) (hp : Continuous p) (C : B → Set E)
    (hAdd : ∀ x u v, u ∈ C x → v ∈ C x → u + v ∈ C x)
    (hScale : ∀ (x : B) (a : ℝ) (v : E), 0 < a → v ∈ C x → a • v ∈ C x)
    (hLocal : ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ InjOn p U ∧
      ∃ v, ∀ y ∈ U, v ∈ C y) :
    ∃ v : B → E, Continuous v ∧ (∀ x, v x ∈ C x) ∧
      ∀ x, ∃ (K : ℝ≥0) (f : P → E), ContDiff ℝ ∞ f ∧
        LipschitzWith K f ∧ v =ᶠ[𝓝 x] f ∘ p := by
  obtain ⟨v,hv,hC,hSmooth,_⟩ := exists_inwardDirection_with_prescribed_local_physical_smooth
    p hp C ∅ Set.finite_empty (fun _ ↦ 0) hAdd hScale (fun x ↦ by
      obtain ⟨U,hU,hx,hInj,v,hv⟩ := hLocal x
      exact ⟨U,hU,hx,hInj,v,by simp,hv⟩)
  exact ⟨v,hv,hC,hSmooth⟩

end LeanGeometry.Ilmanen1995
