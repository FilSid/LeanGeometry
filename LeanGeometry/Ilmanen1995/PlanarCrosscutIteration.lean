module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutConnectivity
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Connected.Clopen

/-! # Iterated proper crosscuts in a complex chart -/

namespace LeanGeometry.Ilmanen1995

open Set Function

/-- Remove the closed material segments in the specified order. -/
@[expose] public noncomputable def planarCrosscutDomain (U : Set ℂ) : List (ℂ × ℂ) → Set ℂ
  | [] => U
  | e :: rest => planarCrosscutDomain (U \ segment ℝ e.1 e.2) rest

/-- A cut records the original geometric segment, its proper endpoints,
the two distinct current complementary components, and connectedness
after its removal. -/
public structure ProperPlanarCrosscut (U : Set ℂ) (p q : ℂ) : Prop where
  distinct : p ≠ q
  left_frontier : p ∈ frontier U
  right_frontier : q ∈ frontier U
  inside : openSegment ℝ p q ⊆ U
  meets_complement : segment ℝ p q ∩ Uᶜ = {p,q}
  embedded : Topology.IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val)
  proper : IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val)
  different_components : q ∉ connectedComponentIn Uᶜ p
  connected_after : IsConnected (U \ segment ℝ p q)

/-- A finite sequence of genuine cuts in the successive material domains. -/
public inductive ProperPlanarCrosscutChain : Set ℂ → List (ℂ × ℂ) → Prop
  | nil {U : Set ℂ} (connected : IsConnected U) : ProperPlanarCrosscutChain U []
  | cons {U : Set ℂ} {p q : ℂ} {rest : List (ℂ × ℂ)} (connected : IsConnected U)
      (first : ProperPlanarCrosscut U p q)
      (tail : ProperPlanarCrosscutChain (U \ segment ℝ p q) rest) :
      ProperPlanarCrosscutChain U ((p,q) :: rest)

/-- At a specified position in the sequence the cut is proper in the
domain obtained by all preceding cuts. -/
public theorem ProperPlanarCrosscutChain.at_step {U : Set ℂ} {before after : List (ℂ × ℂ)}
    {p q : ℂ} (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after)) :
    ProperPlanarCrosscut (planarCrosscutDomain U before) p q := by
  induction before generalizing U with
  | nil =>
      cases h with
      | cons _ hc _ => exact hc
  | cons e rest ih =>
      rcases e with ⟨s,t⟩
      cases h with
      | cons _ _ hTail => exact ih hTail

/-- A partial cut domain lies in the original domain and avoids every
closed segment already removed. -/
public theorem planarCrosscutDomain_subset_avoiding (U : Set ℂ) (cuts : List (ℂ × ℂ)) :
    planarCrosscutDomain U cuts ⊆ U ∧
      ∀ e ∈ cuts, Disjoint (planarCrosscutDomain U cuts) (segment ℝ e.1 e.2) := by
  induction cuts generalizing U with
  | nil => exact ⟨Subset.rfl, by simp⟩
  | cons e rest ih =>
      obtain ⟨hs,hD⟩ := ih (U \ segment ℝ e.1 e.2)
      refine ⟨hs.trans sdiff_subset, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact disjoint_left.mpr fun _ hx hf ↦ (hs hx).2 hf
      · exact hD f hf

/-- The new open arc misses the original complement and every older
closed cut. A new endpoint can lie on the interior of an older edge. -/
public theorem ProperPlanarCrosscutChain.openSegment_avoids_earlier
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after)) :
    Disjoint (openSegment ℝ p q) Uᶜ ∧
      ∀ e ∈ before, Disjoint (openSegment ℝ p q) (segment ℝ e.1 e.2) := by
  have hCut := (h.at_step).inside
  have hOld := planarCrosscutDomain_subset_avoiding U before
  exact ⟨disjoint_left.mpr (fun _ hx hy ↦ hy (hOld.1 (hCut hx))),
    fun e he ↦ (hOld.2 e he).mono_left hCut⟩

private theorem componentIn_finite_closed_union {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (K : ι → Set X) (hK : ∀ k, IsClosed (K k)) (hConn : ∀ k, IsConnected (K k))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j)) (i : ι) {p : X} (hp : p ∈ K i) :
    connectedComponentIn (⋃ j, K j) p = K i := by
  classical
  let Z := ⋃ j : {j : ι // j ≠ i}, K j.val
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun j ↦ hK j.val
  have hDZ : Disjoint (K i) Z := by
    refine disjoint_left.mpr ?_
    intro z hz hzZ
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzZ
    exact disjoint_left.mp (hDis j.property) hj hz
  have hCover : (⋃ j, K j) = K i ∪ Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨i,hz⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨j.val,hj⟩
  rw [hCover]
  have hh := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_connectedComponentIn (F := K i ∪ Z) (x := p)) (K i) Z (hK i) hZ
    (connectedComponentIn_subset _ _) (by rw [hDZ.inter_eq, inter_empty])
  exact subset_antisymm (hh.resolve_right (fun h ↦ disjoint_left.mp hDZ hp
    (h (mem_connectedComponentIn (Or.inl hp)))))
    ((hConn i).isPreconnected.subset_connectedComponentIn hp subset_union_left)

/-- A finite partition into nonempty connected closed pieces indexes
the actual connected components of its union. -/
public theorem exists_equiv_components_finite_closed_union {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (K : ι → Set X) (hK : ∀ k, IsClosed (K k)) (hConn : ∀ k, IsConnected (K k))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    Nonempty (ι ≃ ConnectedComponents ↥(⋃ j, K j)) := by
  classical
  choose p hp using fun k ↦ (hConn k).nonempty
  let C := ⋃ j, K j
  let pt (j : ι) : C := ⟨p j,mem_iUnion.mpr ⟨j,hp j⟩⟩
  let label (j : ι) := ConnectedComponents.mk (pt j)
  have hMem (i : ι) (z : C) (hz : z.val ∈ K i) :
      z ∈ connectedComponent (pt i) := by
    have heq := componentIn_finite_closed_union K hK hConn hDis i (hp i)
    change connectedComponentIn C (pt i).val = K i at heq
    rw [← heq, connectedComponentIn_eq_image (pt i).property] at hz
    obtain ⟨w,hw,hwz⟩ := hz
    exact Subtype.ext hwz ▸ hw
  have hBij : Bijective label := by
    constructor
    · intro i j hij
      by_contra! hne
      have hm : pt i ∈ connectedComponent (pt j) := ConnectedComponents.coe_eq_coe'.mp hij
      have hz : (pt i).val ∈ connectedComponentIn C (pt j).val := by
        rw [connectedComponentIn_eq_image (pt j).property]
        exact mem_image_of_mem _ hm
      have hj := componentIn_finite_closed_union K hK hConn hDis j (hp j)
      exact disjoint_left.mp (hDis hne) (hp i) (hj ▸ hz)
    · intro c
      obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨j,hj⟩ := mem_iUnion.mp z.property
      exact ⟨j,(ConnectedComponents.coe_eq_coe'.mpr (hMem j z hj)).symm⟩
  exact ⟨Equiv.ofBijective label hBij⟩

/-- Every stage of an admitted finite cut sequence is connected. -/
public theorem ProperPlanarCrosscutChain.connected_at_prefix {U : Set ℂ}
    {before after : List (ℂ × ℂ)} (h : ProperPlanarCrosscutChain U (before ++ after)) :
    IsConnected (planarCrosscutDomain U before) := by
  induction before generalizing U with
  | nil =>
      cases h with
      | nil hc => exact hc
      | cons hc _ _ => exact hc
  | cons e rest ih =>
      rcases e with ⟨p,q⟩
      cases h with
      | cons _ _ hTail => exact ih hTail

private theorem card_omit_label {ι : Type*} [Finite ι] (i : ι) :
    Nat.card {j : ι // j ≠ i} = Nat.card ι - 1 := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let : Fintype {j : ι // j = i} := Fintype.ofFinite _
  let : Fintype {j : ι // j ≠ i} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card]

private theorem exists_crosscutChain_of_card (m : ℕ) :
    ∀ {ι : Type*} [Finite ι], Nat.card ι = m + 1 →
    ∀ (K : ι → Set ℂ), (∀ k, IsClosed (K k)) → (∀ k, IsConnected (K k)) →
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) →
    ∀ (exterior : ι), (∀ k, k ≠ exterior → IsCompact (K k)) →
    IsConnected (⋃ k, K k)ᶜ →
    let U := (⋃ k, K k)ᶜ
    ∃ cuts : List (ℂ × ℂ), cuts.length = m ∧ ProperPlanarCrosscutChain U cuts ∧
      IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length = m + 1 := by
  classical
  induction m with
  | zero =>
      intro ι _ hCard K hK hConn hDis exterior hCompact hU U
      refine ⟨[],rfl,.nil hU, ?_, ?_⟩
      · have hSingle := (Nat.card_eq_one_iff_unique.mp hCard).1
        have hEq : (⋃ k, K k) = K exterior :=
          subset_antisymm (iUnion_subset (fun k ↦ hSingle.elim k exterior ▸ subset_rfl))
            (subset_iUnion K exterior)
        change IsConnected ((⋃ k, K k)ᶜ)ᶜ
        rw [compl_compl,hEq]
        exact hConn exterior
      · intro before after hEq
        have hb : before = [] := (List.append_eq_nil_iff.mp hEq.symm).1
        subst before
        change Finite (ConnectedComponents ↥((⋃ k, K k)ᶜ)ᶜ) ∧
          Nat.card (ConnectedComponents ↥((⋃ k, K k)ᶜ)ᶜ) + 0 = 0 + 1
        rw [compl_compl,add_zero]
        obtain ⟨e⟩ := exists_equiv_components_finite_closed_union K hK hConn hDis
        exact ⟨Finite.of_injective e.symm e.symm.injective, (Nat.card_congr e).symm.trans hCard⟩
  | succ m ih =>
      intro ι _ hCard K hK hConn hDis exterior hCompact hU U
      have hExists : ∃ i : ι, i ≠ exterior := by
        by_contra! h
        have hOne := Nat.card_eq_one_iff_exists.mpr ⟨exterior,h⟩
        omega
      obtain ⟨i,hi⟩ := hExists
      obtain ⟨j,hij,p,hp,q,hq,hne,hIn,hEnds,hEmb,hProper,hNewConn,hMerged,hUntouched⟩ :=
        exists_connected_cut_merging_compact_complement_component K hK hConn hDis i
          (hCompact i hi) ⟨exterior,hi⟩ hU
      let P := segment ℝ p q
      let U' := U \ P
      let ι' := {k : ι // k ≠ i}
      let j' : ι' := ⟨j,hij.symm⟩
      let exterior' : ι' := ⟨exterior,hi.symm⟩
      let K' (k : ι') : Set ℂ := if k.val = j then K i ∪ K j ∪ P else K k.val
      have hPcompact : IsCompact P := by
        rw [show P = _ from segment_eq_image_lineMap ℝ p q]
        exact isCompact_Icc.image AffineMap.lineMap_continuous
      have hSegD (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : Disjoint P (K k) := by
        refine disjoint_left.mpr ?_
        intro z hz hzK
        have hzU : z ∉ U := fun hh ↦ hh (mem_iUnion.mpr ⟨k,hzK⟩)
        have hz' : z ∈ ({p,q} : Set ℂ) := hEnds ▸ (show z ∈ P ∩ Uᶜ from ⟨hz,hzU⟩)
        rcases mem_insert_iff.mp hz' with rfl | hz'
        · exact disjoint_left.mp (hDis hki) hzK hp.1
        · have hzq : z = q := mem_singleton_iff.mp hz'
          subst z
          exact disjoint_left.mp (hDis hkj) hzK hq.1
      have hK' (k : ι') : IsClosed (K' k) := by
        by_cases hk : k.val = j
        · simpa only [K',ite_eq_left hk] using ((hK i).union (hK j)).union hPcompact.isClosed
        · simpa only [K',ite_eq_right hk] using hK k.val
      have hpNew : p ∈ (U')ᶜ := fun hz ↦ hz.1 (mem_iUnion.mpr ⟨i,hp.1⟩)
      have hConn' (k : ι') : IsConnected (K' k) := by
        by_cases hk : k.val = j
        · simp only [K',ite_eq_left hk]
          rw [← hMerged]
          exact isConnected_connectedComponentIn_iff.mpr hpNew
        · simpa only [K',ite_eq_right hk] using hConn k.val
      have hCompact' (k : ι') (hkE : k ≠ exterior') : IsCompact (K' k) := by
        have hkE' : k.val ≠ exterior := fun he ↦ hkE (Subtype.ext he)
        by_cases hk : k.val = j
        · have hjE : j ≠ exterior := hk ▸ hkE'
          simpa only [K',ite_eq_left hk] using ((hCompact i hi).union (hCompact j hjE)).union hPcompact
        · simpa only [K',ite_eq_right hk] using hCompact k.val hkE'
      have hMergedDis (k : ι') (hk : k.val ≠ j) : Disjoint (K i ∪ K j ∪ P) (K k.val) := by
        refine disjoint_left.mpr ?_
        rintro z ((hz | hz) | hz) hz'
        · exact disjoint_left.mp (hDis k.property) hz' hz
        · exact disjoint_left.mp (hDis hk) hz' hz
        · exact disjoint_left.mp (hSegD k.val k.property hk) hz hz'
      have hDis' : Pairwise (fun k l ↦ Disjoint (K' k) (K' l)) := by
        intro k l hn
        have hne' : k.val ≠ l.val := fun h ↦ hn (Subtype.ext h)
        by_cases hk : k.val = j <;> by_cases hl : l.val = j
        · exact (hne' (hk.trans hl.symm)).elim
        · simpa only [K',ite_eq_left hk,ite_eq_right hl] using hMergedDis l hl
        · simpa only [K',ite_eq_right hk,ite_eq_left hl] using (hMergedDis k hk).symm
        · simpa only [K',ite_eq_right hk,ite_eq_right hl] using hDis hne'
      have hCover' : (⋃ k, K' k) = U'ᶜ := by
        change (⋃ k, K' k) = (((⋃ k, K k)ᶜ) \ P)ᶜ
        rw [compl_sdiff,compl_compl,union_comm]
        ext z
        constructor
        · intro hz
          obtain ⟨k,hk⟩ := mem_iUnion.mp hz
          by_cases hkj : k.val = j
          · simp only [K',ite_eq_left hkj] at hk
            rcases hk with (hk | hk) | hk
            · exact Or.inl (mem_iUnion.mpr ⟨i,hk⟩)
            · exact Or.inl (mem_iUnion.mpr ⟨j,hk⟩)
            · exact Or.inr hk
          · exact Or.inl (mem_iUnion.mpr ⟨k.val,by simpa only [K',ite_eq_right hkj] using hk⟩)
        · rintro (hz | hz)
          · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
            by_cases hki : k = i
            · exact mem_iUnion.mpr ⟨j',by simp only [K',j',ite_true]; exact Or.inl (Or.inl (hki ▸ hk))⟩
            · by_cases hkj : k = j
              · exact mem_iUnion.mpr ⟨j',by simp only [K',j',ite_true]; exact Or.inl (Or.inr (hkj ▸ hk))⟩
              · exact mem_iUnion.mpr ⟨⟨k,hki⟩,by simpa only [K',ite_eq_right hkj] using hk⟩
          · exact mem_iUnion.mpr ⟨j',by simp only [K',j',ite_true]; exact Or.inr hz⟩
      have hNewU : (⋃ k, K' k)ᶜ = U' := by rw [hCover',compl_compl]
      have hCard' : Nat.card ι' = m + 1 := by rw [card_omit_label i,hCard]; omega
      obtain ⟨rest,hRest,hChain,hFinal,hCount⟩ := ih hCard' K' hK' hConn' hDis' exterior' hCompact'
        (hNewU.symm ▸ hNewConn)
      rw [hNewU] at hChain hFinal hCount
      have hDistinctComp : q ∉ connectedComponentIn Uᶜ p := by
        change q ∉ connectedComponentIn (⋃ k, K k)ᶜᶜ p
        rw [compl_compl,componentIn_finite_closed_union K hK hConn hDis i hp.1]
        exact fun hh ↦ disjoint_left.mp (hDis hij) hh hq.1
      let cut : ProperPlanarCrosscut U p q :=
        ⟨hne,hp.2,hq.2,hIn,hEnds,hEmb,hProper,hDistinctComp,hNewConn⟩
      refine ⟨(p,q)::rest,by simp only [List.length_cons,hRest],.cons hU cut hChain,hFinal,?_⟩
      intro before after hPrefix
      cases before with
      | nil =>
        change Finite (ConnectedComponents ↥((⋃ k, K k)ᶜ)ᶜ) ∧
          Nat.card (ConnectedComponents ↥((⋃ k, K k)ᶜ)ᶜ) + 0 = m.succ + 1
        rw [compl_compl,add_zero]
        obtain ⟨e⟩ := exists_equiv_components_finite_closed_union K hK hConn hDis
        exact ⟨Finite.of_injective e.symm e.symm.injective,(Nat.card_congr e).symm.trans hCard⟩
      | cons first prior =>
        have hEq := List.cons.inj hPrefix
        rw [← hEq.1]
        obtain ⟨hFinite,hNum⟩ := hCount prior after hEq.2
        refine ⟨hFinite,?_⟩
        change Nat.card (ConnectedComponents ↥(planarCrosscutDomain U' prior)ᶜ) +
          (prior.length + 1) = m.succ + 1
        omega

/-- Successive proper cuts merge a finite closed complement to one
component. All but the distinguished exterior component are compact.
Every prefix has its exact remaining component count, and all open
stages are connected. -/
public theorem exists_planarCrosscutChain_to_connected_complement
    {ι : Type*} [Finite ι] (K : ι → Set ℂ)
    (hK : ∀ k, IsClosed (K k)) (hConn : ∀ k, IsConnected (K k))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (exterior : ι) (hCompact : ∀ k, k ≠ exterior → IsCompact (K k))
    (hU : IsConnected (⋃ k, K k)ᶜ) :
    let U := (⋃ k, K k)ᶜ
    ∃ cuts : List (ℂ × ℂ), cuts.length = Nat.card ι - 1 ∧ ProperPlanarCrosscutChain U cuts ∧
      IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length = Nat.card ι := by
  have hPos : 0 < Nat.card ι := @Nat.card_pos ι ⟨exterior⟩ _
  have hEq : Nat.card ι = Nat.card ι - 1 + 1 := by omega
  obtain ⟨cuts,hlen,hChain,hFinal,hCount⟩ := exists_crosscutChain_of_card _ hEq K hK hConn hDis exterior hCompact hU
  refine ⟨cuts,hlen,hChain,hFinal,fun before after h ↦ ?_⟩
  exact ⟨(hCount before after h).1,(hCount before after h).2.trans hEq.symm⟩

end LeanGeometry.Ilmanen1995
