module

public import LeanGeometry.Ilmanen1995.CompactInwardDirectionField
import Mathlib.Topology.Separation.Regular

/-! # Compatible inward directions with a local Lipschitz material readout -/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Metric Topology
open scoped BigOperators NNReal

variable {B P E : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [MetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lipschitzWith_physicalTent_smul (x : P) (r : ℝ) (v : E) :
    LipschitzWith ‖v‖₊ (fun y : P ↦ max (r - dist y x) 0 • v) := by
  have hTent : LipschitzWith 1 (fun y : P ↦ max (r - dist y x) 0) := by
    simpa using ((LipschitzWith.const (α := P) r).sub (LipschitzWith.dist_left x)).max_const 0
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (hTent.dist_le_mul a b) (norm_nonneg v)

/-- Locally injective projection lets a metric tent be restricted to one
visit without losing its local physical Lipschitz readout anywhere on
the abstract boundary. -/
private theorem exists_physicalTent
    {p : B → P} (hp : Continuous p) {i : B} {U : Set B}
    (hU : IsOpen U) (hi : i ∈ U) (hInj : InjOn p U) :
    ∃ (W : Set B) (r : ℝ), IsOpen W ∧ i ∈ W ∧ W ⊆ U ∧ 0 < r ∧
      ∀ y ∈ frontier W, r < dist (p y) (p i) := by
  obtain ⟨W,⟨hiW,hW⟩,hClosure⟩ :=
    (hasBasis_opens_closure i).mem_iff.mp (hU.mem_nhds hi)
  have hClosed : IsClosed (p '' frontier W) := (isClosed_frontier.isCompact.image hp).isClosed
  have hMiss : p i ∉ p '' frontier W := by
    rintro ⟨y,hy,he⟩
    have hiy : y = i := hInj (hClosure hy.1) hi he
    exact hy.2 (hiy.symm ▸ hW.interior_eq.symm ▸ hiW)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds hMiss)
  refine ⟨W,r/2,hW,hiW,subset_closure.trans hClosure,half_pos hr,?_⟩
  intro y hy
  have hout : p y ∉ ball (p i) r := fun h ↦ hBall h ⟨y,hy,rfl⟩
  exact (half_lt_self hr).trans_le (le_of_not_gt hout)

/-- Even when the circle's given parametrization is only continuous, the
strict inward direction can be chosen so that near every boundary visit
it is a Lipschitz function of the actual material coordinates. Distinct
visits with the same projected point may select different directions.
Only injectivity of the projection in each visit's neighborhood is used. -/
public theorem exists_inwardDirection_with_local_physical_lipschitz
    (p : B → P) (hp : Continuous p) (C : B → Set E)
    (hAdd : ∀ x u v, u ∈ C x → v ∈ C x → u + v ∈ C x)
    (hScale : ∀ (x : B) (a : ℝ) (v : E), 0 < a → v ∈ C x → a • v ∈ C x)
    (hLocal : ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ InjOn p U ∧
      ∃ v, ∀ y ∈ U, v ∈ C y) :
    ∃ v : B → E, Continuous v ∧ (∀ x, v x ∈ C x) ∧
      ∀ x, ∃ (K : ℝ≥0) (f : P → E), LipschitzWith K f ∧ v =ᶠ[𝓝 x] f ∘ p := by
  classical
  choose U hU hU0 hInj a ha using hLocal
  choose W r hW hW0 hWU hr hFront using
    fun x ↦ exists_physicalTent hp (hU x) (hU0 x) (hInj x)
  let w (i x : B) : ℝ := if x ∈ W i then max (r i - dist (p x) (p i)) 0 else 0
  let N (i : B) := W i ∩ p ⁻¹' ball (p i) (r i)
  have hN (i : B) : IsOpen (N i) := (hW i).inter (isOpen_ball.preimage hp)
  have hN0 (i : B) : i ∈ N i := ⟨hW0 i,mem_ball_self (hr i)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover N hN
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hN0 x⟩)
  let F (T : Finset B) (x : B) : E := ∑ i ∈ T, w i x • a i
  have hLocalTerm (i x : B) : ∃ (K : ℝ≥0) (f : P → E), LipschitzWith K f ∧
      (fun y ↦ w i y • a i) =ᶠ[𝓝 x] f ∘ p := by
    by_cases hi : x ∈ W i
    · refine ⟨_,_,lipschitzWith_physicalTent_smul (p i) (r i) (a i),?_⟩
      filter_upwards [(hW i).mem_nhds hi] with y hy
      simp [w,hy]
    · refine ⟨0,fun _ ↦ 0,LipschitzWith.const _,?_⟩
      by_cases hc : x ∈ closure (W i)
      · have hf : x ∈ frontier (W i) := ⟨hc,by simpa only [(hW i).interior_eq] using hi⟩
        have hBig : {y : B | r i < dist (p y) (p i)} ∈ 𝓝 x :=
          (isOpen_lt continuous_const ((continuous_id.dist continuous_const).comp hp)).mem_nhds
            (hFront i x hf)
        filter_upwards [hBig] with y hy
        have hy' : r i - dist (p y) (p i) ≤ 0 := sub_nonpos.mpr (le_of_lt hy)
        simp [w,hy']
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
        have hy' : y ∉ W i := fun he ↦ hy (subset_closure he)
        simp [w,hy']
  have hLocalSum (T : Finset B) (x : B) :
      ∃ (K : ℝ≥0) (f : P → E), LipschitzWith K f ∧ F T =ᶠ[𝓝 x] f ∘ p := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨0,fun _ ↦ 0,LipschitzWith.const _,by simp [F,Function.comp_def]⟩
    | @insert i T hi hT =>
      obtain ⟨K,f,hK,hf⟩ := hLocalTerm i x
      obtain ⟨L,g,hL,hg⟩ := hT
      refine ⟨K+L,fun u ↦ f u+g u,hK.add hL,?_⟩
      filter_upwards [hf,hg] with y hy₁ hy₂
      change w i y • a i = f (p y) at hy₁
      change F T y = g (p y) at hy₂
      change F (insert i T) y = f (p y)+g (p y)
      rw [show F (insert i T) y = w i y • a i + F T y from Finset.sum_insert hi,hy₁,hy₂]
  refine ⟨F s,?_ ,?_,hLocalSum s⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨_,f,hf,hEq⟩ := hLocalSum s x
    exact ((hf.continuous.comp hp).continuousAt (x := x)).congr hEq.symm
  · intro x
    have hPositive {i : B} : 0 < w i x ↔ x ∈ N i := by
      by_cases hi : x ∈ W i <;> simp [w,N,hi,mem_ball,sub_pos]
    have hTerm {i : B} (hi : 0 < w i x) : w i x • a i ∈ C x :=
      hScale x _ _ hi (ha i x (hWU i (hPositive.mp hi).1))
    have hZero {i : B} (hi : ¬0 < w i x) : w i x • a i = 0 := by
      have hw : 0 ≤ w i x := by by_cases h : x ∈ W i <;> simp [w,h]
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

end LeanGeometry.Ilmanen1995
