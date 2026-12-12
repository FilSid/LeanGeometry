module

public import LeanGeometry.GMT.QValued.DLSCircleSobolev
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finset.Sort

/-! # Irreducibility and endpoint permutations on the circle

DLS Definition 1.4, Proposition 1.5. The angular cut uses two endpoints.
Any nonempty proper union of cycles gives a Sobolev decomposition.
Exchanging two sheets after any interior collision changes the sign of
the endpoint permutation, so an irreducible loop has no collisions.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {p : ℝ≥0∞}

/-- Decomposition into two positive multiplicities, with equality on the
whole cut interval for the continuous representatives. -/
@[expose] def IsCircleReducible (p : ℝ≥0∞) (f : ℝ → Sym E Q) : Prop :=
  ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
    ∃ (g : ℝ → Sym E K) (h : ℝ → Sym E L), IsCircleSobolev p g ∧ IsCircleSobolev p h ∧
      ∀ x ∈ 𝓘, (g x).val + (h x).val = (f x).val

/-- DLS Definition 1.4. -/
@[expose] def IsCircleIrreducible (p : ℝ≥0∞) (f : ℝ → Sym E Q) : Prop :=
  0 < Q ∧ IsCircleSobolev p f ∧ ¬ IsCircleReducible p f

/-- A summand with its multiplicity. -/
abbrev CirclePiece (E : Type*) := Σ K : ℕ, ℝ → Sym E K

/-- Every Sobolev loop of positive multiplicity is a nonempty finite
sum of irreducible Sobolev loops (DLS Proposition 1.5, first assertion). -/
theorem dls_circle_decomposition (hQ : 0 < Q) {f : ℝ → Sym E Q} (h : IsCircleSobolev p f) :
    ∃ l : List (CirclePiece E), l ≠ [] ∧ (∀ g ∈ l, IsCircleIrreducible p g.2) ∧
      (l.map Sigma.fst).sum = Q ∧
      ∀ x ∈ 𝓘, (l.map fun g => (g.2 x).val).sum = (f x).val := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases hr : IsCircleReducible p f
    · obtain ⟨K,L,hK,hL,he,g,k,hg,hk,hu⟩ := hr
      obtain ⟨s,hs,hs',hs'',hsum⟩ := ih K (by omega) hK hg
      obtain ⟨t,_,ht',ht'',htum⟩ := ih L (by omega) hL hk
      refine ⟨s ++ t,by simp [hs],?_,by simp [hs'',ht'',he],?_⟩
      · intro v hv
        exact (List.mem_append.mp hv).elim (hs' v) (ht' v)
      · intro x hx
        rw [List.map_append,List.sum_append,hsum x hx,htum x hx,hu x hx]
    · refine ⟨[⟨Q,f⟩],by simp,?_,by simp,by simp⟩
      simpa using (show IsCircleIrreducible p f from ⟨hQ,h,hr⟩)

variable {f : ℝ → Sym E Q} {u : ℝ → Fin Q → E} {σ : Equiv.Perm (Fin Q)}

private def subfamily (u : ℝ → Fin Q → E) (s : Finset (Fin Q)) (t : ℝ) : Sym E s.card :=
  ⟨s.val.map (u t),by simp⟩

private theorem subfamily_sobolev (hu : IsCircleSelection p f u) (hp : 1 ≤ p)
    (he : ∀ i, u 𝓛 i = u 0 (σ i)) (s : Finset (Fin Q)) (hs : ∀ i, σ i ∈ s ↔ i ∈ s) :
    IsCircleSobolev p (subfamily u s) := by
  have hm : s.map σ.toEmbedding = s := by
    ext i
    rw [Finset.mem_map]
    exact ⟨fun ⟨j,hj,h⟩ => h ▸ (hs j).mpr hj,fun hi =>
      ⟨σ.symm i,(hs _).mp (by simpa),σ.apply_symm_apply _⟩⟩
  let e := (s.orderEmbOfFin rfl).toEmbedding
  have hm' : (Finset.univ.map e).val = s.val := congrArg Finset.val (s.map_orderEmbOfFin_univ rfl)
  rw [Finset.map_val,Finset.val_univ_fin] at hm'
  have hv : IsCircleSelection p (subfamily u s) (fun t i => u t (e i)) := by
    obtain ⟨_,V,hV,hd,hv⟩ := hu
    refine ⟨fun t _ => ?_,V,hV,hd,fun x hx y hy hxy i => hv x hx y hy hxy (e i)⟩
    change _ = s.val.map (u t)
    rw [← hm',Multiset.map_map,Multiset.map_coe,List.ofFn_eq_map]
    rfl
  apply hv.sobolev hp
  apply Subtype.ext
  change s.val.map (u 𝓛) = s.val.map (u 0)
  have hm'' := congrArg Finset.val hm
  rw [Finset.map_val] at hm''
  exact (congrArg (fun v => s.val.map v) (show u 𝓛 = u 0 ∘ σ from funext he)).trans
    ((Multiset.map_map _ _ _).symm.trans (congrArg (Multiset.map (u 0)) hm''))

/-- Every endpoint matching of every controlled selection of an
irreducible Sobolev loop is transitive, including the case Q = 1. -/
theorem IsCircleIrreducible.isCycleOn (h : IsCircleIrreducible p f)
    (hu : IsCircleSelection p f u) (he : ∀ i, u 𝓛 i = u 0 (σ i)) :
    σ.IsCycleOn univ := by
  classical
  refine ⟨σ.bijOn (fun _ => iff_of_true trivial trivial),?_⟩
  intro i _ j _
  by_contra hne
  let s := Finset.univ.filter (σ.SameCycle i)
  have hs (k) : k ∈ s ↔ σ.SameCycle i k := by simp [s]
  have hst (k) : σ k ∈ s ↔ k ∈ s := by rw [hs,hs,Equiv.Perm.sameCycle_apply_right]
  have hct (k) : σ k ∈ sᶜ ↔ k ∈ sᶜ := by simp [hst]
  have hcard : s.card + sᶜ.card = Q := by
    simp
  apply h.2.2
  refine ⟨s.card,sᶜ.card,Finset.card_pos.mpr ⟨i,(hs i).mpr (Equiv.Perm.SameCycle.rfl)⟩,
    Finset.card_pos.mpr ⟨j,Finset.mem_compl.mpr (mt (hs j).mp hne)⟩,hcard,
    subfamily u s,subfamily u sᶜ,subfamily_sobolev hu h.2.1.1 he s hst,
    subfamily_sobolev hu h.2.1.1 he sᶜ hct,fun x hx => ?_⟩
  change s.val.map (u x) + sᶜ.val.map (u x) = _
  rw [← Multiset.map_add,← Finset.disjUnion_val s sᶜ disjoint_compl_right,
    Finset.disjUnion_eq_union,Finset.union_compl,Finset.val_univ_fin,
    Multiset.map_coe,← List.ofFn_eq_map,hu.1 x hx]


open Equiv.Perm in
private theorem swap_no_cycle {i j : Fin Q} (hne : i ≠ j)
    (h : σ.IsCycleOn univ) : ¬ (σ * Equiv.swap i j).IsCycleOn univ := by
    have sign_full {τ : Equiv.Perm (Fin Q)} (hτ : τ.IsCycleOn univ) :
        sign τ = -(-1) ^ Q := by
      have hnt : (univ : Set (Fin Q)).Nontrivial := ⟨i,trivial,j,trivial,hne⟩
      have hτ' := isCycle_iff_exists_isCycleOn.mpr
        (show ∃ s : Set (Fin Q), s.Nontrivial ∧ τ.IsCycleOn s ∧
          ∀ ⦃x⦄, ¬Function.IsFixedPt (⇑τ) x → x ∈ s from ⟨_,hnt,hτ,fun _ _ => trivial⟩)
      have hs : τ.support = Finset.univ :=
        Finset.eq_univ_of_forall (fun _ => mem_support.mpr (hτ.apply_ne hnt trivial))
      rw [hτ'.sign,hs,Finset.card_univ,Fintype.card_fin]
    intro ht
    have he := (sign_full ht).trans (sign_full h).symm
    rw [map_mul,sign_swap hne] at he
    have hf := mul_left_cancel (he.trans (mul_one (sign σ)).symm)
    exact (by decide : (-1 : ℤˣ) ≠ 1) hf

/-- Any two sheets of a controlled selection of an irreducible loop are
distinct at every time, including the cut point. -/
theorem IsCircleIrreducible.injective (h : IsCircleIrreducible p f)
    (hu : IsCircleSelection p f u) {t : ℝ} (ht : t ∈ 𝓘) : Function.Injective (u t) := by
  have hL : 0 ≤ 𝓛 := by positivity
  obtain ⟨σ,hσ⟩ := enumeration_perm ((hu.1 𝓛 (right_mem_Icc.mpr hL)).trans
    ((congrArg Subtype.val h.2.1.2.2.1).trans (hu.1 0 (left_mem_Icc.mpr hL)).symm))
  have he (i) : u 𝓛 i = u 0 (σ i) := congrFun hσ.symm i
  intro i j hij
  by_contra hne
  let τ := Equiv.swap i j
  have hs (k) : u t (τ k) = u t k := by
    by_cases hi : k = i
    · simpa [hi,τ] using hij.symm
    by_cases hj : k = j
    · simpa [hj,τ] using hij
    rw [show τ k = k from Equiv.swap_apply_of_ne_of_ne hi hj]
  let v (s : ℝ) := if s ≤ t then u s else u s ∘ τ
  have hv₁ {s : ℝ} (h : s ≤ t) (k) : v s k = u s k := by simp [v,h]
  have hv₂ {s : ℝ} (h : t ≤ s) (k) : v s k = u s (τ k) := by
    rcases h.eq_or_lt with rfl | h
    · exact (hv₁ le_rfl k).trans (hs k).symm
    · simp [v,h.not_ge]
  apply swap_no_cycle hne (h.isCycleOn hu he)
  refine h.isCycleOn (u := v) ?_ (fun k => ?_)
  · obtain ⟨hval,V,hV,hd,hv⟩ := hu
    refine ⟨?_,V,hV,hd,?_⟩
    · intro s hst
      unfold v
      split_ifs
      · exact hval s hst
      · exact (Multiset.coe_eq_coe.mpr (τ.ofFn_comp_perm _)).trans (hval s hst)
    intro x hx y hy hxy k
    rcases le_total t x with htx | hxt
    · rw [hv₂ htx,hv₂ (htx.trans hxy)]
      exact hv x hx y hy hxy _
    rcases le_total y t with hyt | hty
    · rw [hv₁ hxt,hv₁ hyt]
      exact hv x hx y hy hxy _
    rw [hv₁ hxt,hv₂ hty]
    apply (dist_triangle _ (u t k) _).trans
    have hright := hv t ht y hy hty (τ k)
    rw [hs k] at hright
    exact (add_le_add (hv x hx t ht hxt k) hright).trans_eq (by ring)
  · rw [hv₂ ht.2,hv₁ ht.1]
    exact he (τ k)

/-- Full support in Proposition 1.5(i), expressed without a decidable
equality requirement on the target. -/
theorem IsCircleIrreducible.nodup [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : IsCircleIrreducible p f) (t : ℝ) (ht : t ∈ 𝓘) :
    (f t).val.Nodup := by
  obtain ⟨u,hu⟩ := h.2.1.selection
  rw [← hu.1 t ht,Multiset.coe_nodup,List.nodup_ofFn]
  exact h.injective hu ht

end LeanGeometry.QValued
