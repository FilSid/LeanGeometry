module

public import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concatenating the actual closed children of a linear subdivision

An increasing interval subdivision identifies just the terminal parameter of
one cell with the initial parameter of the next. Continuous child paths that
agree at those exact seams descend to one continuous closed path.
-/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped unitInterval Topology

variable {m : ℕ}

private def traversalNode (q : Fin (m+1) → ℝ) (b : Bool) (k : Fin (m+1)) : ℝ :=
  if b then 1 - q k.rev else q k

private theorem strictMono_traversalNode (q : Fin (m+1) → ℝ) (hq : StrictMono q)
    (b : Bool) : StrictMono (traversalNode q b) := by
  cases b
  · exact hq
  · intro j k h
    exact sub_lt_sub_left (hq (Fin.rev_lt_rev.mpr h)) 1

private theorem directedParameter_val (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I)
    (b : Bool) (j : Fin m) (t : I) :
    (materialSubdivisionDirectedParameter q hq b j t).val =
      lineMap (traversalNode q b j.castSucc) (traversalNode q b j.succ) t.val := by
  cases b
  · rfl
  · simp only [materialSubdivisionDirectedParameter,materialSubdivisionDirectedNode,
      traversalNode,ite_true,unitInterval.coe_symm_eq,lineMap_apply_module,smul_eq_mul]
    ring

/-- Every collision of normalized parent parameters in the ordered child
intervals is literally one adjacent seam (or the same child and parameter). -/
public theorem materialSubdivisionDirectedParameter_eq_iff
    (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I) (hStrict : StrictMono q)
    (b : Bool) (j k : Fin m) (s t : I) :
    materialSubdivisionDirectedParameter q hq b j s =
      materialSubdivisionDirectedParameter q hq b k t ↔
    (j = k ∧ s = t) ∨ (j.val+1 = k.val ∧ s = 1 ∧ t = 0) ∨
      (k.val+1 = j.val ∧ t = 1 ∧ s = 0) := by
  let p := traversalNode q b
  have hp := strictMono_traversalNode q hStrict b
  let P := materialSubdivisionDirectedParameter q hq b
  have hline (j : Fin m) (s : I) :
      (P j s).val = lineMap (p j.castSucc) (p j.succ) s.val :=
    directedParameter_val q hq b j s
  have hLt (j : Fin m) : p j.castSucc < p j.succ := hp Fin.castSucc_lt_succ
  have hMem (j : Fin m) (s : I) : (P j s).val ∈ Icc (p j.castSucc) (p j.succ) := by
    rw [hline,← segment_eq_Icc (hLt j).le]
    exact lineMap_mem_segment ℝ _ _ s.property
  have hAdjacent (j k : Fin m) (hj : j < k) (s t : I) (he : P j s = P k t) :
      j.val+1 = k.val ∧ s = 1 ∧ t = 0 := by
    have hjk : j.succ ≤ k.castSucc := hj
    have hLe := hp.monotone hjk
    have hS := (hMem j s).2
    have hT := (hMem k t).1
    have hEq := congrArg Subtype.val he
    have hNodes : p j.succ = p k.castSucc :=
      hLe.antisymm (hT.trans (hEq.symm.trans_le hS))
    have hAB : j.val+1 = k.val := congrArg Fin.val (hp.injective hNodes)
    have hsone : s = 1 := by
      apply Subtype.ext
      apply lineMap_injective ℝ (hLt j).ne
      rw [show (1 : I).val = 1 by rfl,lineMap_apply_one]
      exact (hline j s).symm.trans (hS.antisymm (hNodes.le.trans (hT.trans_eq hEq.symm)))
    have htzero : t = 0 := by
      apply Subtype.ext
      apply lineMap_injective ℝ (hLt k).ne
      rw [show (0 : I).val = 0 by rfl,lineMap_apply_zero]
      exact (hline k t).symm.trans ((hEq.symm.trans_le (hS.trans hNodes.le)).antisymm hT)
    exact ⟨hAB,hsone,htzero⟩
  have hMeet (j k : Fin m) (hjk : j.val+1 = k.val) : P j 1 = P k 0 := by
    apply Subtype.ext
    rw [hline,hline,show (1 : I).val = 1 by rfl,show (0 : I).val = 0 by rfl,
      lineMap_apply_one,lineMap_apply_zero,show j.succ = k.castSucc from Fin.ext hjk]
  constructor
  · intro h
    change P j s = P k t at h
    rcases lt_trichotomy j k with hj | rfl | hk
    · exact Or.inr (Or.inl (hAdjacent j k hj s t h))
    · apply Or.inl
      refine ⟨rfl,Subtype.ext ?_⟩
      apply lineMap_injective ℝ (hLt j).ne
      rw [← hline,← hline,h]
    · exact Or.inr (Or.inr (hAdjacent k j hk t s h.symm))
  · rintro (⟨rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩)
    · rfl
    · exact hMeet j k h
    · exact (hMeet k j h).symm

private theorem continuous_materialSubdivisionDirectedParameter
    (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I) (b : Bool) (j : Fin m) :
    Continuous (materialSubdivisionDirectedParameter q hq b j) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def,directedParameter_val,lineMap_apply_module,smul_eq_mul]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private theorem continuous_discrete_fin_child_family
    {X : Type*} [TopologicalSpace X] (γ : Fin m → I → X) (hγ : ∀ j, Continuous (γ j)) :
    Continuous (fun z : Fin m × I ↦ γ z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hZ : ∀ᶠ y : Fin m × I in nhds z, y.1 = z.1 :=
    continuous_fst.continuousAt.eventually
      (isOpen_discrete ({z.1} : Set (Fin m)) |>.mem_nhds (mem_singleton _))
  apply ((hγ z.1).comp continuous_snd).continuousAt.congr_of_eventuallyEq
  exact hZ.mono fun y he ↦ by change γ y.1 y.2 = γ z.1 y.2; rw [he]

/-- A seam-matched family on the exact directed child parameters gives one
continuous parent path. Agreement is required in the target space itself,
so this also concatenates genuinely lifted shores. -/
public theorem exists_closedPath_of_materialSubdivisionDirectedChildren
    {X : Type*} [TopologicalSpace X] (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I)
    (hStrict : StrictMono q) (b : Bool)
    (hCover : Surjective (fun z : Fin m × I ↦ materialSubdivisionDirectedParameter q hq b z.1 z.2))
    (γ : Fin m → I → X) (hC : ∀ j, Continuous (γ j))
    (hJoin : ∀ (j k : Fin m), j.val+1 = k.val → γ j 1 = γ k 0) :
    ∃ L : I → X, Continuous L ∧
      (∀ j t, L (materialSubdivisionDirectedParameter q hq b j t) = γ j t) ∧
      ∀ R : I → X, (∀ j t, R (materialSubdivisionDirectedParameter q hq b j t) = γ j t) → R = L := by
  let P (z : Fin m × I) := materialSubdivisionDirectedParameter q hq b z.1 z.2
  let Q := Quotient (Setoid.ker P)
  let map : Q → I := Quotient.lift P (fun _ _ h ↦ h)
  have hMap : Continuous map := (continuous_discrete_fin_child_family _ (fun j ↦
    continuous_materialSubdivisionDirectedParameter q hq b j)).quotient_lift _
  have hMapI : Injective map := by
    rintro a t h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep t
    exact Quotient.sound h
  have hMapS : Surjective map := by
    intro x
    obtain ⟨z,hz⟩ := hCover x
    exact ⟨Quotient.mk _ z,hz⟩
  let H := (hMap.isClosedEmbedding hMapI).isEmbedding.toHomeomorphOfSurjective hMapS
  have hRel (u v : Fin m × I) (h : P u = P v) : γ u.1 u.2 = γ v.1 v.2 := by
    rcases u with ⟨j,s⟩
    rcases v with ⟨k,t⟩
    rcases (materialSubdivisionDirectedParameter_eq_iff q hq hStrict b j k s t).mp h with
      ⟨rfl,rfl⟩ | ⟨hjk,rfl,rfl⟩ | ⟨hkj,rfl,rfl⟩
    · rfl
    · exact hJoin j k hjk
    · exact (hJoin k j hkj).symm
  let g : Q → X := Quotient.lift (fun z : Fin m × I ↦ γ z.1 z.2) hRel
  let L := g ∘ H.symm
  have hEval (j : Fin m) (t : I) : L (P (j,t)) = γ j t := by
    change g (H.symm (H (Quotient.mk _ (j,t)))) = γ j t
    rw [H.symm_apply_apply]
    rfl
  refine ⟨L,?_ ,hEval,?_⟩
  · exact ((continuous_discrete_fin_child_family _ hC).quotient_lift _).comp H.symm.continuous
  · intro R hR
    funext x
    obtain ⟨⟨j,t⟩,rfl⟩ := hCover x
    exact (hR j t).trans (hEval j t).symm

end LeanGeometry.Ilmanen1995
