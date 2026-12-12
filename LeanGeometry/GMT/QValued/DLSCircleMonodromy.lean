module

public import LeanGeometry.GMT.QValued.DLSCircleDecomposition

/-! # The monodromy criterion for irreducibility

DLS Proposition 1.5. Relabeling the sheets along the unique cycle gives
a parametrization of an irreducible loop starting at any prescribed sheet.
For the converse, continuation on the cut interval forces a proper
Sobolev summand to contain either every sheet or none.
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

/-- The endpoint identifications when traversing the sheets of a cyclic
selection in order. In particular the last endpoint returns to sheet 0. -/
@[expose] def IsCyclicSelection (u : ℝ → Fin Q → E) : Prop :=
  ∀ i j, i.val + 1 = j.val ∨ (i.val + 1 = Q ∧ j.val = 0) → u 𝓛 i = u 0 j

variable {f : ℝ → Sym E Q} {u : ℝ → Fin Q → E}

/-- A path that stays on a loop with distinct sheets and starts at the
i-th sheet must remain on that sheet throughout the interval. -/
theorem dls_circle_continuation (hu : ∀ t ∈ 𝓘, Function.Injective (u t))
    (hc : ∀ i, ContinuousOn (fun t => u t i) 𝓘)
    {v : ℝ → E} (hv : ContinuousOn v 𝓘)
    (hm : ∀ t ∈ 𝓘, ∃ i, u t i = v t) {i : Fin Q} (h0 : u 0 i = v 0) :
    ∀ t ∈ 𝓘, u t i = v t := by
  let A (j : Fin Q) : Set 𝓘 := {t | u t j = v t}
  have hclosed (j) : IsClosed (A j) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hc j))
      (continuousOn_iff_continuous_domRestrict.mp hv)
  have hcompl : (A i)ᶜ = ⋃ j : {j // j ≠ i}, A j.val := by
    ext t
    rw [mem_compl_iff,mem_iUnion]
    constructor
    · intro h
      obtain ⟨j,hj⟩ := hm t t.2
      exact ⟨⟨j,fun he => h (he ▸ hj)⟩,hj⟩
    · rintro ⟨⟨j,hj⟩,(he : u t j = v t)⟩ (hi : u t i = v t)
      exact hj (hu t t.2 (he.trans hi.symm))
  have hopen : IsOpen (A i) :=
    isClosed_compl_iff.mp (hcompl.symm ▸ isClosed_iUnion_of_finite (fun j => hclosed j.val))
  let : PreconnectedSpace 𝓘 := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hfull := (show IsClopen (A i) from ⟨hclosed i,hopen⟩).eq_univ
    ⟨⟨0,left_mem_Icc.mpr (by positivity)⟩,h0⟩
  exact fun t ht => (show (⟨t,ht⟩ : 𝓘) ∈ A i by rw [hfull]; trivial)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first sheet of a cyclic ordering can be chosen arbitrarily among
the values at the cut. -/
theorem IsCircleIrreducible.cyclic (h : IsCircleIrreducible p f)
    {z : E} (hz : z ∈ (f 0).val) :
    ∃ u, IsCircleSelection p f u ∧ IsCyclicSelection u ∧
      ∀ i : Fin Q, i.val = 0 → u 0 i = z := by
  have hL : 0 ≤ 𝓛 := by positivity
  obtain ⟨v,hv⟩ := h.2.1.selection
  have hv0 := hv.1 0 (left_mem_Icc.mpr hL)
  rw [←hv0,Multiset.mem_coe,List.mem_ofFn] at hz
  obtain ⟨k,hk⟩ := hz
  obtain ⟨σ,hσ⟩ := enumeration_perm ((hv.1 𝓛 (right_mem_Icc.mpr hL)).trans
    ((congrArg Subtype.val h.2.1.2.2.1).trans hv0.symm))
  have he (i) : v 𝓛 i = v 0 (σ i) := congrFun hσ.symm i
  have ht : σ.IsCycleOn (Finset.univ : Finset (Fin Q)) := by
    rw [Finset.coe_univ]
    exact h.isCycleOn hv he
  have hh := ht.injOn_pow_apply (Finset.mem_univ k)
  have hc := ht.pow_card_apply (Finset.mem_univ k)
  rw [Finset.card_univ,Fintype.card_fin] at hh hc
  let a (i : Fin Q) := (σ ^ i.val) k
  have ha : Function.Injective a :=
    fun i j hij => Fin.ext (hh i.isLt j.isLt hij)
  let ρ : Equiv.Perm (Fin Q) := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
  refine ⟨fun t => v t ∘ ρ,?_,?_,?_⟩
  · obtain ⟨hval,V,hV,hd,hvel⟩ := hv
    exact ⟨fun t ht' => (Multiset.coe_eq_coe.mpr (ρ.ofFn_comp_perm _)).trans (hval t ht'),
      V,hV,hd,fun x hx y hy hxy i => hvel x hx y hy hxy (ρ i)⟩
  · intro i j hi
    change v 𝓛 ((σ ^ i.val) k) = v 0 ((σ ^ j.val) k)
    rw [he,← Equiv.Perm.mul_apply,← pow_succ']
    rcases hi with hi | ⟨hi,hj⟩
    · rw [hi]
    · rw [hi,hj,hc,pow_zero,Equiv.Perm.one_apply]
  · intro i hi
    change v 0 ((σ ^ i.val) k) = z
    rw [hi,pow_zero,Equiv.Perm.one_apply,hk]

private theorem summand_step {K : ℕ} {g : ℝ → Sym E K} (hg : IsCircleSobolev p g)
    (hu : ∀ t ∈ 𝓘, Function.Injective (u t))
    (hc : ∀ i, ContinuousOn (fun t => u t i) 𝓘)
    (he : IsCyclicSelection u)
    (hm : ∀ t ∈ 𝓘, ∀ x ∈ (g t).val, ∃ i, u t i = x) (i j : Fin Q)
    (hij : i.val + 1 = j.val ∨ (i.val + 1 = Q ∧ j.val = 0)) (hi : u 0 i ∈ (g 0).val) :
    u 0 j ∈ (g 0).val := by
  have hL : 0 ≤ 𝓛 := by positivity
  obtain ⟨w,hw⟩ := hg.selection
  rw [← hw.1 0 (left_mem_Icc.mpr hL),Multiset.mem_coe,List.mem_ofFn] at hi
  obtain ⟨k,hk⟩ := hi
  have hmem (t) (ht : t ∈ 𝓘) : w t k ∈ (g t).val := by
    rw [← hw.1 t ht,Multiset.mem_coe,List.mem_ofFn]
    exact ⟨k,rfl⟩
  have heq := dls_circle_continuation hu hc (hw.continuousOn k)
    (fun t ht => hm t ht _ (hmem t ht)) hk.symm
  rw [← he i j hij,heq 𝓛 (right_mem_Icc.mpr hL),← hg.2.2.1]
  exact hmem _ (right_mem_Icc.mpr hL)

/-- A cyclic continuous labeling with distinct sheets rules out a
decomposition into lower positive multiplicities. -/
theorem dls_irreducible_of_cyclic (hQ : 0 < Q) (hf : IsCircleSobolev p f)
    (hu : ∀ t ∈ 𝓘, (List.ofFn (u t) : Multiset E) = (f t).val)
    (hc : ∀ i, ContinuousOn (fun t => u t i) 𝓘)
    (he : IsCyclicSelection u) (hn : ∀ t ∈ 𝓘, (f t).val.Nodup) :
    IsCircleIrreducible p f := by
  have h0 : (0:ℝ) ∈ 𝓘 := left_mem_Icc.mpr (by positivity)
  have hinj (t) (ht : t ∈ 𝓘) : Function.Injective (u t) := by
    simpa only [← hu t ht,Multiset.coe_nodup,List.nodup_ofFn] using hn t ht
  have mem (t) (ht : t ∈ 𝓘) (z) : z ∈ (f t).val ↔ ∃ i, u t i = z := by
    rw [← hu t ht,Multiset.mem_coe,List.mem_ofFn]
  refine ⟨hQ,hf,?_⟩
  rintro ⟨K,L,hK,hL,_,g,k,hg,hk,hs⟩
  have hdis : Disjoint (g 0).val (k 0).val :=
    (Multiset.nodup_add.mp (by rw [hs 0 h0]; exact hn 0 h0)).2.2
  let P (i : Fin Q) := u 0 i ∈ (g 0).val
  have hboth (i : Fin Q) : u 0 i ∈ (g 0).val ∨ u 0 i ∈ (k 0).val := by
    rw [← Multiset.mem_add,hs _ h0,mem _ h0]
    exact ⟨i,rfl⟩
  have step (i j : Fin Q) (hij : i.val + 1 = j.val) : P i ↔ P j := by
    constructor
    · exact summand_step hg hinj hc he (fun t ht z hz => (mem t ht z).mp
        (by rw [← hs t ht]; exact Multiset.mem_add.mpr (.inl hz))) i j (.inl hij)
    · intro hj
      by_contra hi
      have h' := summand_step hk hinj hc he (fun t ht z hz => (mem t ht z).mp
        (by rw [← hs t ht]; exact Multiset.mem_add.mpr (.inr hz))) i j (.inl hij)
          ((hboth i).resolve_left hi)
      exact Multiset.disjoint_left.mp hdis hj h'
  have hsame (i : Fin Q) : P i ↔ P ⟨0,hQ⟩ := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < Q := by omega
      exact (step ⟨i,hlt⟩ ⟨i+1,hi⟩ rfl).symm.trans (ih hlt)
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (g 0).val.card by rw [(g 0).property]; exact hK)
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (k 0).val.card by rw [(k 0).property]; exact hL)
  obtain ⟨i,rfl⟩ := (mem 0 h0 x).mp (by rw [← hs 0 h0]; exact Multiset.mem_add.mpr (.inl hx))
  obtain ⟨j,rfl⟩ := (mem 0 h0 y).mp (by rw [← hs 0 h0]; exact Multiset.mem_add.mpr (.inr hy))
  exact Multiset.disjoint_left.mp hdis ((hsame j).mpr ((hsame i).mp hx)) hy

end LeanGeometry.QValued
