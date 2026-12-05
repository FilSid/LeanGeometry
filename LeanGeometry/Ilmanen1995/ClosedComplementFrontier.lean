module

public import LeanGeometry.Ilmanen1995.PlanarComplementFrontierConnected
public import LeanGeometry.Ilmanen1995.PlanarComplementNeighborhoods
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! # Connected frontiers of closed complementary components in a plane -/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology

/-- A closed connected cover can be enlarged to a connected open cover
inside prescribed neighborhoods of its two members. Normality keeps the
new overlap inside any chosen neighborhood of the original overlap. -/
theorem isPreconnected_inter_of_closed_cover_of_simplyConnected
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {P Q : Set X}
    (hP : IsClosed P) (hQ : IsClosed Q) (hCover : P ∪ Q = univ)
    (hPC : IsConnected P) (hQC : IsConnected Q) :
    IsPreconnected (P ∩ Q) := by
  intro R S hR hS hSub hx hy
  by_contra hBad
  let T := P ∩ Q
  let A := T ∩ R
  let B := T ∩ S
  have hAB : Disjoint A B := disjoint_left.mpr fun z hz hz' ↦ hBad ⟨z,hz.1,hz.2,hz'.2⟩
  have hA : IsClosed A := by
    have he : A = T \ S := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.1,fun hs ↦ disjoint_left.mp hAB hz ⟨hz.1,hs⟩⟩,
        fun hz ↦ ⟨hz.1,(hSub hz.1).resolve_right hz.2⟩⟩
    rw [he]
    exact (hP.inter hQ).sdiff hS
  have hB : IsClosed B := by
    have he : B = T \ R := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.1,fun hr ↦ disjoint_left.mp hAB ⟨hz.1,hr⟩ hz⟩,
        fun hz ↦ ⟨hz.1,(hSub hz.1).resolve_left hz.2⟩⟩
    rw [he]
    exact (hP.inter hQ).sdiff hR
  obtain ⟨R',S',hR',hS',hRA,hSB,hDis'⟩ := normal_separation hA hB hAB
  let W := R' ∪ S'
  have hW : IsOpen W := hR'.union hS'
  have hTW : T ⊆ W := fun z hz ↦ (hSub hz).elim
    (fun hr ↦ Or.inl (hRA ⟨hz,hr⟩)) (fun hs ↦ Or.inr (hSB ⟨hz,hs⟩))
  have hSep : Disjoint (P \ W) (Q \ W) :=
    disjoint_left.mpr fun z hz hz' ↦ hz.2 (hTW ⟨hz.1,hz'.1⟩)
  obtain ⟨P₀,Q₀,hPo,hQo,hPS,hQS,hDis⟩ := normal_separation (hP.sdiff hW) (hQ.sdiff hW) hSep
  have hPW : P ⊆ P₀ ∪ W := fun z hz ↦ by
    by_cases hn : z ∈ W
    · exact Or.inr hn
    · exact Or.inl (hPS ⟨hz,hn⟩)
  have hQW : Q ⊆ Q₀ ∪ W := fun z hz ↦ by
    by_cases hn : z ∈ W
    · exact Or.inr hn
    · exact Or.inl (hQS ⟨hz,hn⟩)
  obtain ⟨p,hp⟩ := hPC.nonempty
  obtain ⟨q,hq⟩ := hQC.nonempty
  let U := connectedComponentIn (P₀ ∪ W) p
  let V := connectedComponentIn (Q₀ ∪ W) q
  have hU : IsOpen U := (hPo.union hW).connectedComponentIn
  have hV : IsOpen V := (hQo.union hW).connectedComponentIn
  have hPU : P ⊆ U := hPC.isPreconnected.subset_connectedComponentIn hp hPW
  have hQV : Q ⊆ V := hQC.isPreconnected.subset_connectedComponentIn hq hQW
  have hUV : U ∪ V = univ := eq_univ_of_univ_subset
    (hCover ▸ union_subset_union hPU hQV)
  have hUW : U ∩ V ⊆ W := by
    intro z hz
    have hzP : z ∈ P₀ ∪ W := connectedComponentIn_subset _ _ hz.1
    have hzQ : z ∈ Q₀ ∪ W := connectedComponentIn_subset _ _ hz.2
    by_contra hn
    exact disjoint_left.mp hDis (hzP.resolve_right hn) (hzQ.resolve_right hn)
  have hC := isPreconnected_inter_of_open_cover_of_simplyConnected hU hV hUV
    isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
  have hPQ : P ∩ Q ⊆ U ∩ V := inter_subset_inter hPU hQV
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,_,hzR,hzS⟩ := hC R' S' hR' hS' hUW
    ⟨x,hPQ hx.1,hRA hx⟩ ⟨y,hPQ hy.1,hSB hy⟩
  exact disjoint_left.mp hDis' hzR hzS

/-- Removing one closed complementary component of a nonempty connected
open planar domain leaves a connected set. Every other complementary
component attaches at a point of the closure of the original domain. -/
theorem isConnected_compl_connectedComponentIn_planarComplement
    {P : Set ℂ} (hP : IsOpen P) (hConn : IsConnected P)
    {w : ℂ} : IsConnected (connectedComponentIn Pᶜ w)ᶜ := by
  let K := connectedComponentIn Pᶜ w
  have hPK : P ⊆ Kᶜ := fun _ hx hk ↦ connectedComponentIn_subset _ _ hk hx
  obtain ⟨p,hp⟩ := hConn.nonempty
  let A (z : ↥(Kᶜ)) := P ∪ connectedComponentIn Pᶜ z.val
  have hU : Kᶜ = ⋃ z, A z := by
    apply Subset.antisymm
    · intro x hx
      refine mem_iUnion_of_mem ⟨x,hx⟩ ?_
      by_cases h : x ∈ P
      · exact Or.inl h
      · exact Or.inr (mem_connectedComponentIn h)
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      rcases hz with h | h
      · exact hPK h
      · intro hK
        have hzC : z.val ∈ Pᶜ := connectedComponentIn_nonempty_iff.mp ⟨x,h⟩
        have hEq := (connectedComponentIn_eq h).trans (connectedComponentIn_eq hK).symm
        apply z.property
        change z.val ∈ connectedComponentIn Pᶜ w
        rw [← hEq]
        exact mem_connectedComponentIn hzC
  have hA (z : ↥(Kᶜ)) : IsPreconnected (A z) := by
    by_cases hz : z.val ∈ Pᶜ
    · obtain ⟨x,hxP,hxC⟩ := planar_complement_component_meets_frontier hP hConn.nonempty hz
      have hInsert : IsPreconnected (insert x P) := hConn.isPreconnected.subset_closure
        (subset_insert _ _) (insert_subset (frontier_subset_closure hxP) subset_closure)
      have hUnion : insert x P ∪ connectedComponentIn Pᶜ z.val = A z := by
        rw [insert_union,insert_eq_of_mem (mem_union_right _ hxC)]
      rw [← hUnion]
      exact hInsert.union x (mem_insert _ _) hxC isPreconnected_connectedComponentIn
    · change IsPreconnected (P ∪ connectedComponentIn Pᶜ z.val)
      rw [connectedComponentIn_eq_empty hz,union_empty]
      exact hConn.isPreconnected
  exact ⟨⟨p,hPK hp⟩,hU.symm ▸ isPreconnected_iUnion
    ⟨p,mem_iInter.mpr (fun _ ↦ Or.inl hp)⟩ hA⟩

/-- The frontier of every closed complementary component of an open
connected planar domain is connected. No boundary regularity is needed. -/
theorem isConnected_frontier_connectedComponentIn_planarComplement
    {P : Set ℂ} (hP : IsOpen P) (hConn : IsConnected P)
    {w : ℂ} (hw : w ∈ Pᶜ) : IsConnected (frontier (connectedComponentIn Pᶜ w)) := by
  let K := connectedComponentIn Pᶜ w
  have hK : IsClosed K := by
    change IsClosed (connectedComponentIn Pᶜ w)
    rw [connectedComponentIn_eq_image hw]
    exact hP.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr hw
  have hExt : IsConnected Kᶜ := isConnected_compl_connectedComponentIn_planarComplement hP hConn
  have hCover : K ∪ closure Kᶜ = univ :=
    eq_univ_of_univ_subset ((union_compl_self K) ▸ union_subset_union_right K subset_closure)
  let _ : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun x : ℂ ↦ Metric.nhds_basis_ball (x := x))
    (fun x r hr ↦ (convex_ball x r).isPathConnected ⟨x,Metric.mem_ball_self hr⟩)
  have hPre := isPreconnected_inter_of_closed_cover_of_simplyConnected hK isClosed_closure
    hCover hKconn hExt.closure
  change IsConnected (frontier K)
  have hFront : frontier K = K ∩ closure Kᶜ := by rw [frontier, hK.closure_eq, closure_compl]; rfl
  refine ⟨?_,hFront.symm ▸ hPre⟩
  rw [frontier_planarComplementComponent_eq hP hw]
  exact planar_complement_component_meets_frontier hP hConn.nonempty hw

end LeanGeometry.Ilmanen1995
