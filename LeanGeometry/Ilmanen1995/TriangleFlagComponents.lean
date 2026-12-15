module

public import LeanGeometry.Ilmanen1995.TriangleFlagComplex
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting faces and components by eliminating a free edge at each step -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped unitInterval

namespace TriangleFlagIncidence

variable {V E T K : Type*} (C : TriangleFlagIncidence V E T)

private def FreeSides : Prop :=
  ∀ S : Set T, S.Nonempty → ∃ t ∈ S, ∃ j : Fin 3,
    ∀ u ∈ S, ∀ i : Fin 3, C.edge u i = C.edge t j → u = t

private def EndsAgree (P : V → Prop) (e : E) : Prop :=
  P (C.endpoint e false) ↔ P (C.endpoint e true)

private theorem ends_agree_iff (P : V → Prop) (t : T) (j : Fin 3) :
    C.EndsAgree P (C.edge t j) ↔ (P (C.vertex t j) ↔ P (C.vertex t (finRotate 3 j))) := by
  have h (a b : V) :
      (∀ i ∈ ({a,b} : Set V), ∀ l ∈ ({a,b} : Set V), P i ↔ P l) ↔ (P a ↔ P b) := by
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    tauto
  rw [EndsAgree, ← h, ← h (C.vertex t j), C.sideEndpoints]

private theorem fill_side (P : V → Prop) (t : T) (j : Fin 3)
    (h : ∀ i, i ≠ j → C.EndsAgree P (C.edge t i)) : C.EndsAgree P (C.edge t j) := by
  simp only [ends_agree_iff] at h ⊢
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases j
  · exact ((h1 (by decide)).trans (h2 (by decide))).symm
  · exact ((h2 (by decide)).trans (h0 (by decide))).symm
  · exact ((h0 (by decide)).trans (h1 (by decide))).symm

private theorem remove_faces (h : C.FreeSides) (S : Finset T) (R : Finset E)
    (he : ∀ t ∈ S, ∀ j, C.edge t j ∈ R) :
    ∃ D : Finset E, D.card + S.card = R.card ∧
      ∀ P : V → Prop, (∀ e ∈ D, C.EndsAgree P e) → ∀ e ∈ R, C.EndsAgree P e := by
  classical
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hh
    · subst S
      exact ⟨R,by simp,fun _ h ↦ h⟩
    obtain ⟨t,ht,j,hj⟩ := h S hh
    have ht' : t ∈ S := ht
    have he' := he t ht' j
    have hi (u : T) (hu : u ∈ S.erase t) (i : Fin 3) : C.edge u i ∈ R.erase (C.edge t j) := by
      obtain ⟨hne,hu'⟩ := Finset.mem_erase.mp hu
      exact Finset.mem_erase.mpr ⟨fun e ↦ hne (hj u hu' i e),he u hu' i⟩
    obtain ⟨D,hD,hh⟩ := ih _ (Finset.erase_ssubset ht') _ hi
    refine ⟨D,?_,fun P hP e hee ↦ ?_⟩
    · rw [← Finset.card_erase_add_one ht',← Finset.card_erase_add_one he',← add_assoc,hD]
    have hm := hh P hP
    by_cases h' : e = C.edge t j
    · rw [h']
      exact C.fill_side P t j fun i hne ↦
        hm _ (Finset.mem_erase.mpr ⟨fun heq ↦ hne (C.edge_injective t heq),he _ ht' i⟩)
    exact hm _ (Finset.mem_erase.mpr ⟨h',hee⟩)

private theorem triangle_constant (P : V → Prop) (h : ∀ e, C.EndsAgree P e)
    (t : T) (j : Fin 3) : P (C.vertex t j) ↔ P (C.vertex t 0) := by
  have hm (i : Fin 3) := (C.ends_agree_iff P t i).mp (h _)
  fin_cases j
  · exact Iff.rfl
  · exact (hm 0).symm
  · exact hm 2

private theorem euler_bound [Finite V] [Finite E] [Finite T] [Finite K]
    (h : C.FreeSides) (r : K → V)
    (hs : ∀ P : V → Prop, (∀ e, C.EndsAgree P e) → (∀ i, P (r i)) → ∀ v, P v) :
    (Nat.card V : ℤ) - Nat.card E + Nat.card T ≤ Nat.card K := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite T
  obtain ⟨D,hD,hP⟩ := C.remove_faces h Finset.univ Finset.univ (fun _ _ _ ↦ Finset.mem_univ _)
  let F (f : V → Bool) : (↥D → Bool) × (K → Bool) :=
    ((fun e ↦ f (C.endpoint e false) ^^ f (C.endpoint e true)),fun i ↦ f (r i))
  have hi : Injective F := by
    intro f g e
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    funext v
    apply hs (fun w ↦ f w = g w) _ (fun i ↦ congrFun h2 i) v
    have he : ∀ a ∈ D, C.EndsAgree (fun w ↦ f w = g w) a := by
      intro a ha
      have hq : (f (C.endpoint a false) ^^ f (C.endpoint a true)) =
          (g (C.endpoint a false) ^^ g (C.endpoint a true)) := congrFun h1 ⟨a,ha⟩
      have hz (p q r s : Bool) (h : (p ^^ q) = (r ^^ s)) : p = r ↔ q = s := by
        revert h
        decide +revert
      exact hz _ _ _ _ hq
    exact fun a ↦ hP _ he a (Finset.mem_univ a)
  have hcard := Nat.card_le_card_of_injective F hi
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fun,Nat.card_fun,← pow_add] at hcard
  have hb : 1 < Nat.card Bool := by simp
  have hcount := (Nat.pow_le_pow_iff_right hb).mp hcard
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_univ] at hcount hD ⊢
  omega

end TriangleFlagIncidence

end LeanGeometry.Ilmanen1995
