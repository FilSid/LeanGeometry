module

public import LeanGeometry.Ilmanen1995.MinimizingCrosscutTransversality
import all LeanGeometry.Ilmanen1995.PlanarCrosscutIteration
import all LeanGeometry.Ilmanen1995.PlanarComplementComponents
import LeanGeometry.Ilmanen1995.CoordinateFaceClosure

/-! # Propagating the actual endpoint minimizers through finite cuts -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped InnerProductSpace Topology

/-- The distance of the two selected endpoints minimizes distance
between the left endpoint's true complementary component and
every other point of the current closed complement. -/
@[expose] public def PlanarCrosscutDistanceMinimum (U : Set ℂ) (p q : ℂ) : Prop :=
  ∀ x ∈ connectedComponentIn Uᶜ p, ∀ y ∈ Uᶜ \ connectedComponentIn Uᶜ p,
    dist p q ≤ dist x y

/-- Every segment in the finite chain retains its global minimizing
comparison in the domain obtained after deleting the preceding cuts. -/
@[expose] public def PlanarCrosscutChainMinimizing (U : Set ℂ) (cuts : List (ℂ × ℂ)) : Prop :=
  ∀ (before after : List (ℂ × ℂ)) (p q : ℂ), cuts = before ++ (p,q) :: after →
    PlanarCrosscutDistanceMinimum (planarCrosscutDomain U before) p q

private theorem exists_minimizing_crosscutChain_of_card (m : ℕ) :
    ∀ {ι : Type*} [Finite ι], Nat.card ι = m + 1 →
    ∀ (K : ι → Set ℂ), (∀ k, IsClosed (K k)) → (∀ k, IsConnected (K k)) →
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) →
    ∀ (exterior : ι), (∀ k, k ≠ exterior → IsCompact (K k)) →
    IsConnected (⋃ k, K k)ᶜ →
    let U := (⋃ k, K k)ᶜ
    ∃ cuts : List (ℂ × ℂ), cuts.length = m ∧ ProperPlanarCrosscutChain U cuts ∧
      IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      PlanarCrosscutChainMinimizing U cuts ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length = m + 1 := by
  classical
  induction m with
  | zero =>
      intro ι _ hCard K hK hConn hDis exterior hCompact hU U
      refine ⟨[],rfl,.nil hU, ?_, ?_, ?_⟩
      · have hSingle := (Nat.card_eq_one_iff_unique.mp hCard).1
        have hEq : (⋃ k, K k) = K exterior :=
          subset_antisymm (iUnion_subset (fun k ↦ hSingle.elim k exterior ▸ subset_rfl))
            (subset_iUnion K exterior)
        change IsConnected ((⋃ k, K k)ᶜ)ᶜ
        rw [compl_compl,hEq]
        exact hConn exterior
      · intro before after p q hEq
        cases before <;> simp at hEq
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
      obtain ⟨j,p,q,hij,hp,hq,cut,hMin⟩ :=
        exists_minimizing_properPlanarCrosscut_of_compact_component K hK hConn hDis i
          (hCompact i hi) ⟨exterior,hi⟩ hU
      obtain ⟨_,hMerged,_⟩ := connectedComponents_merge_along_segment
        K hK hConn hDis hij hp hq cut.inside
      have hNewConn := cut.connected_after
      have hEnds := cut.meets_complement
      have hComp : connectedComponentIn Uᶜ p = K i := by
        change connectedComponentIn (⋃ k, K k)ᶜᶜ p = _
        rw [compl_compl,componentIn_finite_closed_union K hK hConn hDis i hp]
      have hCutMin : PlanarCrosscutDistanceMinimum U p q := by
        intro x hx y hy
        change x ∈ connectedComponentIn Uᶜ p at hx
        change y ∈ Uᶜ \ connectedComponentIn Uᶜ p at hy
        rw [hComp] at hx hy
        have hy' : y ∈ ⋃ k, K k := compl_compl (⋃ k, K k) ▸ hy.1
        obtain ⟨k,hk⟩ := mem_iUnion.mp hy'
        have hk' : k ≠ i := fun he ↦ hy.2 (he ▸ hk)
        exact hMin x hx k hk' y hk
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
        · exact disjoint_left.mp (hDis hki) hzK hp
        · have hzq : z = q := mem_singleton_iff.mp hz'
          subst z
          exact disjoint_left.mp (hDis hkj) hzK hq
      have hK' (k : ι') : IsClosed (K' k) := by
        by_cases hk : k.val = j
        · simpa only [K',ite_eq_left hk] using ((hK i).union (hK j)).union hPcompact.isClosed
        · simpa only [K',ite_eq_right hk] using hK k.val
      have hpNew : p ∈ (U')ᶜ := fun hz ↦ hz.1 (mem_iUnion.mpr ⟨i,hp⟩)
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
      obtain ⟨rest,hRest,hChain,hFinal,hMinRest,hCount⟩ :=
        ih hCard' K' hK' hConn' hDis' exterior' hCompact' (hNewU.symm ▸ hNewConn)
      rw [hNewU] at hChain hFinal hMinRest hCount
      refine ⟨(p,q)::rest,by simp only [List.length_cons,hRest],.cons hU cut hChain,hFinal,?_,?_⟩
      · intro before after p' q' hEq
        cases before with
        | nil =>
          obtain ⟨hpq,_⟩ := List.cons.inj hEq
          cases hpq
          exact hCutMin
        | cons first prior =>
          obtain ⟨hFirst,hTail⟩ := List.cons.inj hEq
          rw [← hFirst]
          exact hMinRest prior after p' q' hTail
      · intro before after hPrefix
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

/-- The same finite planar cut construction with a minimum-distance
record at each prefix. It keeps all properness, connectedness and exact
component counts of the original construction. -/
public theorem exists_minimizing_planarCrosscutChain_to_connected_complement
    {ι : Type*} [Finite ι] (K : ι → Set ℂ)
    (hK : ∀ k, IsClosed (K k)) (hConn : ∀ k, IsConnected (K k))
    (hDis : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (exterior : ι) (hCompact : ∀ k, k ≠ exterior → IsCompact (K k))
    (hU : IsConnected (⋃ k, K k)ᶜ) :
    let U := (⋃ k, K k)ᶜ
    ∃ cuts : List (ℂ × ℂ), cuts.length = Nat.card ι - 1 ∧ ProperPlanarCrosscutChain U cuts ∧
      IsConnected (planarCrosscutDomain U cuts)ᶜ ∧ PlanarCrosscutChainMinimizing U cuts ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length = Nat.card ι := by
  have hPos : 0 < Nat.card ι := @Nat.card_pos ι ⟨exterior⟩ _
  have hEq : Nat.card ι = Nat.card ι - 1 + 1 := by omega
  obtain ⟨cuts,hlen,hChain,hFinal,hMin,hCount⟩ :=
    exists_minimizing_crosscutChain_of_card _ hEq K hK hConn hDis exterior hCompact hU
  refine ⟨cuts,hlen,hChain,hFinal,hMin,fun before after h ↦ ?_⟩
  exact ⟨(hCount before after h).1,(hCount before after h).2.trans hEq.symm⟩

/-- For a bounded connected open planar domain, the minimizers are
retained on a full sequence of proper cuts between its actual closed
complementary components. -/
public theorem exists_minimizing_planarCrosscutChain_of_finite_bounded_domain
    {U : Set ℂ} [Finite (ConnectedComponents ↥Uᶜ)]
    (hU : IsOpen U) (hConn : IsConnected U) (hBound : Bornology.IsBounded U) :
    ∃ cuts : List (ℂ × ℂ), cuts.length = Nat.card (ConnectedComponents ↥Uᶜ) - 1 ∧
      ProperPlanarCrosscutChain U cuts ∧ IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      PlanarCrosscutChainMinimizing U cuts ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Uᶜ) := by
  classical
  let I := ConnectedComponents ↥Uᶜ
  choose rep hRep using (ConnectedComponents.surjective_coe (α := ↥Uᶜ))
  let K (i : I) := connectedComponentIn Uᶜ (rep i).val
  have hK (i : I) : IsClosed (K i) := closed_componentIn hU.isClosed_compl (rep i).property
  have hConnK (i : I) : IsConnected (K i) := isConnected_connectedComponentIn_iff.mpr (rep i).property
  have hDis : Pairwise (fun i j ↦ Disjoint (K i) (K j)) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro z hzI hzJ
    let w : (Uᶜ : Set ℂ) := ⟨z,connectedComponentIn_subset _ _ hzI⟩
    have hi := class_member_of_componentIn w (rep i) hzI
    have hj := class_member_of_componentIn w (rep j) hzJ
    rw [hRep] at hi hj
    exact hij (hi.symm.trans hj)
  have hCover : (⋃ i, K i) = Uᶜ := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact connectedComponentIn_subset _ _ hi
    · intro hz
      let w : (Uᶜ : Set ℂ) := ⟨z,hz⟩
      let i : I := ConnectedComponents.mk w
      exact mem_iUnion.mpr ⟨i,mem_componentIn_of_class w (rep i) (hRep i).symm⟩
  obtain ⟨z,hz,R,hR,hE,hComp⟩ := exists_compact_holes_of_bounded_planar_domain hU hBound
  let exterior : I := ConnectedComponents.mk ⟨z,hz⟩
  have hCompact (i : I) (hi : i ≠ exterior) : IsCompact (K i) := by
    apply hComp (rep i).val (rep i).property
    intro hx
    have heq := class_member_of_componentIn (rep i) ⟨z,hz⟩ hx
    rw [hRep] at heq
    exact hi heq
  have hUeq : (⋃ i, K i)ᶜ = U := by rw [hCover,compl_compl]
  obtain ⟨cuts,hLen,hChain,hFinal,hMin,hCount⟩ :=
    exists_minimizing_planarCrosscutChain_to_connected_complement K hK hConnK hDis exterior hCompact
      (hUeq.symm ▸ hConn)
  rw [hUeq] at hChain hFinal hMin hCount
  exact ⟨cuts,hLen,hChain,hFinal,hMin,hCount⟩

/-- A finite connected-piece frontier cover suffices to construct
the entire minimizing cut chain of the actual bounded planar domain. -/
public theorem exists_minimizing_planarCrosscutChain_of_finite_frontier_cover
    {ι : Type*} [Finite ι] {U : Set ℂ}
    (hU : IsOpen U) (hConn : IsConnected U) (hBound : Bornology.IsBounded U)
    (P : ι → Set ℂ) (hPre : ∀ i, IsPreconnected (P i)) (hSub : ∀ i, P i ⊆ Uᶜ)
    (hFront : frontier U ⊆ ⋃ i, P i) :
    ∃ cuts : List (ℂ × ℂ), cuts.length = Nat.card (ConnectedComponents ↥Uᶜ) - 1 ∧
      ProperPlanarCrosscutChain U cuts ∧ IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      PlanarCrosscutChainMinimizing U cuts ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Uᶜ) := by
  let : Finite (ConnectedComponents ↥Uᶜ) :=
    finite_planar_complement_components_of_frontier_cover hU hConn.nonempty P hPre hSub hFront
  exact exists_minimizing_planarCrosscutChain_of_finite_bounded_domain hU hConn hBound

/-- The actual material coordinate face admits the same proper
embedded cuts as before, with every selected minimum retained in its
complex coordinate chart at the corresponding prefix. -/
public theorem exists_coordinate_face_minimizing_crosscut_chain_with_chart_range {ι κ M : Type*} [Finite κ]
    [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hChart : ∀ i, Metric.closedBall (c i) (r i) ⊆ (e i).target)
    {U G : Set M} (hU : IsOpen U) (hG : IsClosed G)
    (hCover : U ⊆ ⋃ i, (e i).symm '' Metric.ball (c i) (r i))
    (hGraph : ∀ i, frontier ((e i).symm '' Metric.ball (c i) (r i)) ⊆ G)
    {x : M} (hx : x ∈ U \ G)
    (P : κ → Set M) (hPre : ∀ j, IsPreconnected (P j))
    (hPiece : ∀ j, P j ⊆ frontier (connectedComponentIn (U \ G) x))
    (hFront : frontier (connectedComponentIn (U \ G) x) ⊆ ⋃ j, P j) :
    let C := connectedComponentIn (U \ G) x
    ∃ (i : ι) (cuts : List (ℂ × ℂ)),
      let D := e i '' C
      closure C ⊆ (e i).source ∧
      cuts.length = Nat.card (ConnectedComponents ↥Dᶜ) - 1 ∧
      ProperPlanarCrosscutChain D cuts ∧ IsConnected (planarCrosscutDomain D cuts)ᶜ ∧
      PlanarCrosscutChainMinimizing D cuts ∧
      (∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain D before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain D before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Dᶜ)) ∧
      ∀ before after p q, cuts = before ++ (p,q) :: after →
        segment ℝ p q ⊆ (e i).target ∧
        (e i).symm '' openSegment ℝ p q ⊆ C ∧
        Disjoint ((e i).symm '' openSegment ℝ p q) G ∧
        IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) ∧
        IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
  intro C
  obtain ⟨i,hCo,hCc,_,hCChart,hDball,hClosure,hFrontEq,_⟩ :=
    exists_coordinate_chart_of_closed_graph_face e c r hChart hU hG hCover hGraph hx
  let D := e i '' C
  have hClosureSrc : closure C ⊆ (e i).source := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hCChart hy
    exact (e i).map_target (hChart i hz)
  have hCSrc : C ⊆ (e i).source := subset_closure.trans hClosureSrc
  have hDo : IsOpen D := (e i).isOpen_image_of_subset_source hCo hCSrc
  have hDc : IsConnected D := hCc.image _ ((e i).continuousOn.mono hCSrc)
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball.subset hDball
  let Q (j : κ) := e i '' P j
  have hQpre (j : κ) : IsPreconnected (Q j) :=
    (hPre j).image _ ((e i).continuousOn.mono ((hPiece j).trans (frontier_subset_closure.trans hClosureSrc)))
  have hQsub (j : κ) : Q j ⊆ Dᶜ := by
    intro z hz
    have hzF : z ∈ frontier D := hFrontEq ▸ image_mono (hPiece j) hz
    rw [hDo.frontier_eq] at hzF
    exact hzF.2
  have hQfront : frontier D ⊆ ⋃ j, Q j := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := show z ∈ e i '' frontier C from hFrontEq.symm ▸ hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hFront hw)
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ hj⟩
  obtain ⟨cuts,hLen,hChain,hFinal,hMin,hCounts⟩ := exists_minimizing_planarCrosscutChain_of_finite_frontier_cover
    hDo hDc hDb Q hQpre hQsub hQfront
  refine ⟨i,cuts,hClosureSrc,hLen,hChain,hFinal,hMin,hCounts,?_⟩
  intro before after p q hEq
  obtain hCut : ProperPlanarCrosscut (planarCrosscutDomain D before) p q := by
    rw [hEq] at hChain
    exact hChain.at_step
  have hSub : openSegment ℝ p q ⊆ D :=
    hCut.inside.trans (planarCrosscutDomain_subset_avoiding D before).1
  have hMatArc : (e i).symm '' openSegment ℝ p q ⊆ C := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hSub hz
    rwa [(e i).left_inv (hCSrc hw)]
  have hSegIn : segment ℝ p q ⊆ (e i).target := by
    rw [← closure_openSegment]
    have hSegClosure := closure_mono hSub
    rw [← hClosure] at hSegClosure
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hSegClosure hz
    exact (e i).map_source (hClosureSrc hw)
  have hParam (t : Icc (0 : ℝ) 1) : AffineMap.lineMap p q t.val ∈ (e i).target :=
    hSegIn (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ t.property)
  have hEmb : IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
    let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hC : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
      apply continuousOn_univ.mp
      exact (e i).continuousOn_symm.comp (AffineMap.lineMap_continuous.comp continuous_subtype_val).continuousOn
        (fun t _ ↦ hParam t)
    refine hC.isClosedEmbedding (fun s t hst ↦ ?_)
    exact Subtype.ext (AffineMap.lineMap_injective ℝ hCut.distinct
      ((e i).symm.injOn (hParam s) (hParam t) hst))
  exact ⟨hSegIn,hMatArc,disjoint_left.mpr (fun y hy hG' ↦
    (connectedComponentIn_subset _ _ (hMatArc hy)).2 hG'), hEmb,hEmb.isProperMap⟩

/-- Given a finite connected-piece cover of the actual frontier, choose
the chart of the face from the coordinate disk cover and construct its
finite crosscut sequence there. The open material arcs stay in the
original face, and their closed parametrizations are proper embeddings
in the material surface. -/
public theorem exists_coordinate_face_minimizing_crosscut_chain {ι κ M : Type*} [Finite κ]
    [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hChart : ∀ i, Metric.closedBall (c i) (r i) ⊆ (e i).target)
    {U G : Set M} (hU : IsOpen U) (hG : IsClosed G)
    (hCover : U ⊆ ⋃ i, (e i).symm '' Metric.ball (c i) (r i))
    (hGraph : ∀ i, frontier ((e i).symm '' Metric.ball (c i) (r i)) ⊆ G)
    {x : M} (hx : x ∈ U \ G)
    (P : κ → Set M) (hPre : ∀ j, IsPreconnected (P j))
    (hPiece : ∀ j, P j ⊆ frontier (connectedComponentIn (U \ G) x))
    (hFront : frontier (connectedComponentIn (U \ G) x) ⊆ ⋃ j, P j) :
    let C := connectedComponentIn (U \ G) x
    ∃ (i : ι) (cuts : List (ℂ × ℂ)),
      let D := e i '' C
      cuts.length = Nat.card (ConnectedComponents ↥Dᶜ) - 1 ∧
      ProperPlanarCrosscutChain D cuts ∧ IsConnected (planarCrosscutDomain D cuts)ᶜ ∧
      PlanarCrosscutChainMinimizing D cuts ∧
      (∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain D before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain D before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Dᶜ)) ∧
      ∀ before after p q, cuts = before ++ (p,q) :: after →
        (e i).symm '' openSegment ℝ p q ⊆ C ∧
        Disjoint ((e i).symm '' openSegment ℝ p q) G ∧
        IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) ∧
        IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
  intro C
  obtain ⟨i,cuts,_,hN,hChain,hFinal,hMin,hCounts,hArcs⟩ :=
    exists_coordinate_face_minimizing_crosscut_chain_with_chart_range e c r hChart
      hU hG hCover hGraph hx P hPre hPiece hFront
  exact ⟨i,cuts,hN,hChain,hFinal,hMin,hCounts,
    fun before after p q hEq ↦ (hArcs before after p q hEq).2⟩

private theorem isClosed_other_components_of_finite {S : Set ℂ}
    [Finite (ConnectedComponents ↥S)] (hS : IsClosed S) {p : ℂ} (hp : p ∈ S) :
    IsClosed (S \ connectedComponentIn S p) := by
  classical
  let I := ConnectedComponents ↥S
  let cp : I := ConnectedComponents.mk (⟨p,hp⟩ : S)
  choose rep hRep using (ConnectedComponents.surjective_coe (α := ↥S))
  have hEq : S \ connectedComponentIn S p =
      ⋃ i : {i : I // i ≠ cp}, connectedComponentIn S (rep i.val).val := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      let z : S := ⟨x,hx⟩
      let i : I := ConnectedComponents.mk z
      have hi : i ≠ cp := fun h ↦ hx' (mem_componentIn_of_class z ⟨p,hp⟩ h)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_componentIn_of_class z (rep i) (hRep i).symm⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hxS := connectedComponentIn_subset S _ hi
      let z : S := ⟨x,hxS⟩
      refine ⟨hxS,fun hp' ↦ ?_⟩
      have h₁ := class_member_of_componentIn z (rep i.val) hi
      have h₂ := class_member_of_componentIn z ⟨p,hp⟩ hp'
      exact i.property ((hRep i.val).symm.trans (h₁.symm.trans h₂))
  rw [hEq]
  exact isClosed_iUnion_of_finite (fun i ↦ closed_componentIn hS (rep i.val).property)

private theorem isOpen_prefix_crosscutDomain {U : Set ℂ} (hU : IsOpen U) (cuts : List (ℂ × ℂ)) :
    IsOpen (planarCrosscutDomain U cuts) := by
  induction cuts generalizing U with
  | nil => exact hU
  | cons e rest ih =>
    apply ih
    apply hU.sdiff
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- At any prefix of a minimum-retaining cut chain, an original smooth
frontier arc and its positive local defining chart give normal and
strictly inward entry. The complementary parts used for minimization
are constructed from the actual current complement. -/
public theorem PlanarCrosscutChainMinimizing.left_transverse_at_step
    {U : Set ℂ} {cuts before after : List (ℂ × ℂ)} {p q v : ℂ}
    [Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ)]
    (hOpen : IsOpen U) (hProper : ProperPlanarCrosscutChain U cuts)
    (hMin : PlanarCrosscutChainMinimizing U cuts)
    (hStep : cuts = before ++ (p,q) :: after)
    {γ : ℝ → ℂ} {s : ℝ} (hγ : HasDerivAt γ v s) (hγs : γ s = p) (hv : v ≠ 0)
    (hFront : ∀ᶠ t in 𝓝 s, γ t ∈ frontier (planarCrosscutDomain U before))
    {W : Set ℂ} (hW : IsOpen W) (hpW : p ∈ W) {g : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hC : ContinuousOn g W) (hD : HasFDerivAt g L p) (hL : L ≠ 0)
    (hDef : ∀ x ∈ W, x ∈ planarCrosscutDomain U before ↔ 0 < g x) :
    ⟪q-p,v⟫_ℝ = 0 ∧ L v = 0 ∧ 0 < L (q-p) := by
  let D := planarCrosscutDomain U before
  have hU : IsOpen D := isOpen_prefix_crosscutDomain hOpen before
  have cut : ProperPlanarCrosscut D p q := by
    rw [hStep] at hProper
    exact hProper.at_step
  have hp : p ∈ Dᶜ := fun h ↦ cut.left_frontier.2 (hU.interior_eq.symm ▸ h)
  have hq : q ∈ Dᶜ := fun h ↦ cut.right_frontier.2 (hU.interior_eq.symm ▸ h)
  let A := connectedComponentIn Dᶜ p
  let B := Dᶜ \ A
  have hA : A ⊆ Dᶜ := connectedComponentIn_subset _ _
  have hB : IsClosed B := isClosed_other_components_of_finite hU.isClosed_compl hp
  have hDis : Disjoint A B := disjoint_left.mpr fun _ hx hy ↦ hy.2 hx
  have hCover : A ∪ B = Dᶜ := by
    apply le_antisymm
    · rintro _ (hy | hy)
      · exact hA hy
      · exact hy.1
    · intro y hy
      by_cases hy' : y ∈ A
      · exact Or.inl hy'
      · exact Or.inr ⟨hy,hy'⟩
  have hM (x : ℂ) (hx : x ∈ A) : dist p q ≤ dist x q :=
    hMin before after p q hStep x hx q ⟨hq,cut.different_components⟩
  exact cut.left_transverse_of_dist_minimum_on_component hU hCover hB hDis
    (mem_connectedComponentIn hp) hM hγ hγs hv hFront hW hpW hC hD hL hDef

end LeanGeometry.Ilmanen1995
